import OMAReductions.R_Erdos186_erdos_186_variants_pham_zakharov_R1

-- Shorter proof of Erdos186.erdos_186.variants.pham_zakharov.R1.H2
-- Credit: @oskarasi

theorem OMA.solution : OMA.R_Erdos186_erdos_186_variants_pham_zakharov_R1.H2 := fun N => by
  obtain ⟨A, hA, h⟩ := ((Finset.Icc 1 N).powerset.filter Erdos186.NonAveraging).exists_mem_eq_sup
    ⟨∅, by simp [Erdos186.NonAveraging]⟩ Finset.card
  simp at hA
  exact ⟨A, hA.1, hA.2, h.symm⟩
