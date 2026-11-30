import OMAReductions.R_CunninghamChain_infinitely_many_secondKind_chains_R1

-- Shorter proof of step CunninghamChain.infinitely_many_secondKind_chains.R1.H1: primes p ≡ 2 (mod 3), p > 2, have 3 ∣ 2p - 1.
-- Credit: @oskarasi

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1.H1 :=
  Set.infinite_of_forall_exists_gt fun N => by
    obtain ⟨p, hN, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (N + 5) (q := 3) (a := 2) (by norm_num) (by norm_num)
    refine ⟨p, ⟨one_pos, fun i hi => by simpa [Nat.lt_one_iff.1 hi, CunninghamChain.secondKindTerm], fun h => ?_⟩, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).1 (by simp [CunninghamChain.secondKindTerm, Nat.ModEq] at *; omega)
    simp [CunninghamChain.secondKindTerm] at this; omega
