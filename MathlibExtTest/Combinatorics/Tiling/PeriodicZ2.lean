/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Tiling.PeriodicZ2

/-! Client and boundary checks for periodic translational tilings of the integer plane. -/

open scoped Pointwise

-- A unit square occupies one cell of the lattice.
example :
    ∃ (C : Set (ℤ × ℤ)) (Λ : AddSubgroup (ℤ × ℤ)),
      Λ.FiniteIndex ∧ AddSubgroup.IsComplement {(0, 0)} C ∧ C + (Λ : Set (ℤ × ℤ)) = C :=
  let hFC : AddSubgroup.IsComplement ({(0, 0)} : Set (ℤ × ℤ)) Set.univ :=
    AddSubgroup.isComplement_singleton_univ
  hFC.exists_periodic_tiling (Set.finite_singleton _)

-- A translated unit square can serve as the prototile even when its anchor is away from zero.
example :
    ∃ (C : Set (ℤ × ℤ)) (Λ : AddSubgroup (ℤ × ℤ)),
      Λ.FiniteIndex ∧ AddSubgroup.IsComplement {(2, -1)} C ∧ C + (Λ : Set (ℤ × ℤ)) = C :=
  (AddSubgroup.isComplement_singleton_univ (g := ((2, -1) : ℤ × ℤ))).exists_periodic_tiling
    (Set.finite_singleton _)

example (F C : Set (ℤ × ℤ)) (hF : F.Finite) (hFC : AddSubgroup.IsComplement F C) :
    ∃ (C' : Set (ℤ × ℤ)) (Λ : AddSubgroup (ℤ × ℤ)),
      Λ.FiniteIndex ∧ AddSubgroup.IsComplement F C' ∧ C' + (Λ : Set (ℤ × ℤ)) = C' := by
  fail_if_success
    exact AddSubgroup.IsComplement.exists_periodic_tiling (F := F) (C := C) (hFC := hFC)
  fail_if_success
    exact AddSubgroup.IsComplement.exists_periodic_tiling (F := F) (C := C) (hF := hF)
  exact hFC.exists_periodic_tiling hF

-- An empty prototile cannot be used to supply the tiling hypothesis.
example (C : Set (ℤ × ℤ)) : ¬ AddSubgroup.IsComplement ∅ C :=
  fun h => Set.not_nonempty_empty h.nonempty_left

-- If the finiteness premise is dropped, the whole plane is a tile with singleton
-- complement, and no complement can be invariant under a finite-index subgroup.
example :
    AddSubgroup.IsComplement (Set.univ : Set (ℤ × ℤ)) {(0, 0)} ∧
    ¬ (∃ (C : Set (ℤ × ℤ)) (Λ : AddSubgroup (ℤ × ℤ)),
      Λ.FiniteIndex ∧ AddSubgroup.IsComplement Set.univ C ∧ C + (Λ : Set (ℤ × ℤ)) = C) := by
  refine ⟨AddSubgroup.isComplement_univ_singleton, ?_⟩
  rintro ⟨C, Λ, hΛ, hC, hper⟩
  obtain ⟨a, rfl⟩ := AddSubgroup.isComplement_univ_left.mp hC
  obtain ⟨n, hn, _, hmemΛ⟩ := Λ.exists_nsmul_mem_of_index_ne_zero hΛ.index_ne_zero (1, 0)
  have hmem : a + n • ((1, 0) : ℤ × ℤ) ∈ ({a} : Set (ℤ × ℤ)) := by
    rw [← hper]
    exact Set.add_mem_add (Set.mem_singleton a) hmemΛ
  have hzero := add_left_cancel (Set.mem_singleton_iff.mp hmem |>.trans (add_zero a).symm)
  have hx : (n : ℤ) = 0 := by
    simpa using congrArg Prod.fst hzero
  exact hn.ne' (Int.natCast_eq_zero.mp hx)
