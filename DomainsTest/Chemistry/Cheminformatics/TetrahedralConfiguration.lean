/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Cheminformatics.TetrahedralConfiguration

/-! # Regression checks for configurations of a labeled tetrahedral center -/

namespace MathlibExtTest.Chemistry.TetrahedralConfiguration

open Chemistry.TetrahedralConfigurationWanted

/-- The double transposition `(0 1)(2 3)` as a proper rotation: a product of two swaps. -/
private def doubleSwap : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3,
    Equiv.Perm.mem_alternatingGroup.mpr (by
      rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
      decide)⟩

/-- The identity labeling rotated by `doubleSwap`, moving every vertex label. -/
private def rotatedPlacement : Fin 4 ≃ Fin 4 :=
  ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3)⁻¹).trans (Equiv.refl (Fin 4))

/-- The rotated placement lies in the configuration of the identity labeling. -/
private theorem rotatedPlacement_mem :
    rotatedPlacement ∈ configuration (Fin 4) (Equiv.refl (Fin 4)) := by
  apply (tetrahedral_configuration _ _ _).mpr
  exact ⟨doubleSwap, by decide⟩

/-- From configuration membership, the superimposing rotation can be recovered. -/
example : ∃ r : alternatingGroup (Fin 4),
    ∀ v : Fin 4, rotatedPlacement (r.val v) = (Equiv.refl (Fin 4)) v :=
  (tetrahedral_configuration _ _ _).mp rotatedPlacement_mem

/-- The recovered rotation is nontrivial: it moves vertex `0`. -/
example : ∃ r : alternatingGroup (Fin 4), r.val (0 : Fin 4) ≠ 0 := by
  obtain ⟨r, hr⟩ := (tetrahedral_configuration _ _ _).mp rotatedPlacement_mem
  refine ⟨r, ?_⟩
  intro hcon
  have h0 := hr 0
  rw [hcon] at h0
  exact absurd h0 (by decide)

/-- The enantiomeric placement: the identity labeling with vertices `0` and `1` exchanged,
a single swap, hence an odd permutation. -/
private def enantiomerPlacement : Fin 4 ≃ Fin 4 :=
  (Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))

/-- The enantiomer lies outside the configuration of the identity labeling: a
superimposing proper rotation would have to be the odd transposition itself, whose sign
is `-1`, contradicting membership in the alternating group. -/
private theorem enantiomerPlacement_not_mem :
    enantiomerPlacement ∉ configuration (Fin 4) (Equiv.refl (Fin 4)) := by
  rw [tetrahedral_configuration]
  rintro ⟨r, hr⟩
  have hmul : Equiv.swap (0 : Fin 4) 1 * r.val = 1 := by
    apply Equiv.ext
    intro v
    rw [Equiv.Perm.mul_apply]
    simpa [enantiomerPlacement] using hr v
  have heq : r.val = Equiv.swap (0 : Fin 4) 1 := by
    have h2 : Equiv.swap (0 : Fin 4) 1 * r.val
        = Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 1 := by
      rw [hmul, Equiv.swap_mul_self]
    exact mul_left_cancel h2
  have hsign : Equiv.Perm.sign r.val = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp r.property
  rw [heq, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)] at hsign
  exact absurd hsign (by decide)

end MathlibExtTest.Chemistry.TetrahedralConfiguration
