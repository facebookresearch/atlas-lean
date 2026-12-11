/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.KazhdanConstant

open MathlibExt.GroupTheory

-- Every vector of a representation of a trivial group is invariant.
example {G : Type*} [Group G] [Subsingleton G] (S : Finset G) (hS : S.Nonempty) :
    kazhdanDisplacements G S hS = ∅ := by
  let _ : TopologicalSpace G := ⊥
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro d hd
  rcases hd with ⟨H, _, _, _, π, v, hv, hfix, _⟩
  have hv0 := hfix v fun g => by
    rw [Subsingleton.elim g 1]
    exact π.apply_one v
  simp [hv0] at hv

-- Testing only the identity gives zero displacement, without a generation assumption on `S`.
example {G : Type*} [Group G] {d : ℝ}
    (hd : d ∈ kazhdanDisplacements G {1} (Finset.singleton_nonempty _)) : d = 0 := by
  let _ : TopologicalSpace G := ⊥
  rcases hd with ⟨H, _, _, _, π, v, _, _, h⟩
  have hone : (π.toMonoidHom 1 : H →L[ℂ] H) v = v := π.apply_one v
  rw [h, Finset.sup'_singleton, hone, sub_self, norm_zero]
