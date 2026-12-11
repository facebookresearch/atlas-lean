/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.AttachHomotopic

/-!
# Tests for homotopic attaching maps
-/

open CategoryTheory Limits ContinuousMap Set Topology
open scoped unitInterval

namespace MathlibExtTest.AttachHomotopic

private abbrev W := TopCat.of I
private abbrev A := ({0} : Set I)
private abbrev incl : TopCat.of A ⟶ W := TopCat.ofHom (subtypeVal A)

-- The interval has homotopy extension at its left endpoint: project the time-space square
-- diagonally onto its bottom edge and left edge.
private theorem hep : A.HasHomotopyExtensionProperty.{0, 0} := by
  intro Z _ f h h₀
  let clamp := projIcc (0 : ℝ) 1 zero_le_one
  let a : A := ⟨0, rfl⟩
  let F (p : I × I) := f (clamp ((p.2 : ℝ) - p.1))
  let G (p : I × I) := h (clamp ((p.1 : ℝ) - p.2), a)
  have cF : Continuous F := f.continuous.comp (continuous_projIcc.comp (by fun_prop))
  have cG : Continuous G := h.continuous.comp
    ((continuous_projIcc.comp (by fun_prop)).prodMk continuous_const)
  let H : C(I × I, Z) := ⟨fun p ↦ if p.1 ≤ p.2 then F p else G p,
    cF.if_le cG continuous_fst continuous_snd (fun p hp ↦ by
      dsimp [F, G, clamp]; rw [hp]; simp only [sub_self, projIcc_left]; exact (h₀ a).symm)⟩
  refine ⟨H, ?_, ?_⟩
  · intro x; change (if (0 : I) ≤ x then F (0, x) else _) = _
    simp [show (0 : I) ≤ x from bot_le, F, clamp]
  · rintro t ⟨z, hz⟩; obtain rfl : z = 0 := hz
    change (if t ≤ (0 : I) then F (t, 0) else G (t, 0)) = h (t, a)
    split_ifs with ht
    · obtain rfl : t = 0 := le_antisymm ht bot_le
      simpa [F, clamp] using (h₀ a).symm
    · simp [G, clamp]

-- Attach a whisker at two different points of an interval. The old interval is fixed
-- pointwise, not merely sent to itself up to homotopy. Neither attaching map is inferred
-- to be equal to the other.
private abbrev atZero : TopCat.of A ⟶ W := TopCat.const 0
private abbrev atOne : TopCat.of A ⟶ W := TopCat.const 1

example : atZero ≠ atOne ∧
    ∃ e : HomotopyEquiv (pushout incl atZero : TopCat) (pushout incl atOne : TopCat),
      (∀ y : I, e (pushout.inr incl atZero y) = pushout.inr incl atOne y) ∧
      (∀ y : I, e.symm (pushout.inr incl atOne y) = pushout.inr incl atZero y) ∧
      (e.invFun.comp e.toFun).HomotopicRel (ContinuousMap.id _) (range (pushout.inr incl atZero)) ∧
      (e.toFun.comp e.invFun).HomotopicRel (ContinuousMap.id _) (range (pushout.inr incl atOne)) := by
  constructor
  · intro h; exact zero_ne_one (ConcreteCategory.congr_hom h (⟨0, rfl⟩ : A))
  · refine AttachingHomotopy.exists_homotopyEquiv_rel (X := W) (Y := W) (A := A)
      (IsPushout.of_hasPushout incl atZero) (IsPushout.of_hasPushout incl atOne) hep ?_
    exact ⟨{ toContinuousMap := ContinuousMap.fst, map_zero_left := fun _ ↦ rfl,
             map_one_left := fun _ ↦ rfl }⟩

-- For the whole track of this motion, recover the actual zero-time face on every point
-- of the whisker, and a homotopy fixed on its entire attached image (not only on W).
example {P M : TopCat.{0}} {j : W ⟶ P} {k : W ⟶ P}
    (p : IsPushout incl atZero j k) {J : TopCat.of (I × I) ⟶ M} {K : W ⟶ M}
    (m : IsPushout (TopCat.ofHom ((ContinuousMap.id I).prodMap (subtypeVal A)))
      (TopCat.ofHom (ContinuousMap.fst : C(I × A, I))) J K) :
    ∃ (i : P ⟶ M) (r : M ⟶ P), (∀ z : I, i (j z) = J (0, z)) ∧ i ≫ r = 𝟙 P ∧
      (ContinuousMap.id M).HomotopicRel (r ≫ i).hom (range i) := by
  obtain ⟨i, r, hj, _, _, hr, H⟩ := AttachingHomotopy.exists_endpoint_deformation
    (X := W) (Y := W) (A := A) p hep m (fun _ ↦ rfl)
  exact ⟨i, r, hj, hr, H⟩

end MathlibExtTest.AttachHomotopic
