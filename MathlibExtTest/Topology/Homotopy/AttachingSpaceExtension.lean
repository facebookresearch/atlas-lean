/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.AttachingSpaceExtension
import Mathlib.Topology.CompactOpen

/-!
# Tests of homotopy extension after attachment
-/

open TopCat CategoryTheory Limits ContinuousMap Set
open scoped unitInterval

namespace MathlibExtTest.AttachingSpaceExtension

universe u v

-- On a discrete source, prescribe the path on each point of A; use the initial value elsewhere.
private theorem discrete_hep {X : Type*} [TopologicalSpace X] [DiscreteTopology X] (A : Set X) :
    A.HasHomotopyExtensionProperty := by
  classical
  intro Z _ g h h₀
  let d : C(X, C(I, Z)) := ⟨fun x ↦ if hx : x ∈ A then (h.comp prodSwap).curry ⟨x, hx⟩
    else ContinuousMap.const I (g x), continuous_of_discreteTopology⟩
  refine ⟨d.uncurry.comp prodSwap, ?_, ?_⟩
  · intro x; by_cases hx : x ∈ A <;> simp [d, hx, h₀]
  · rintro t ⟨x, hx⟩; simp [d, hx]

-- Glue two of three discrete points to 0 in the interval. The two points really coincide in the
-- pushout, 0 and 1 in the interval remain distinct, and the time-dependent data t*y extend.
example : let X := TopCat.of (Fin 3)
    let Y := TopCat.of (↑I)
    let A : Set X := {0, 1}
    let i := TopCat.ofHom (subtypeVal A)
    let f : TopCat.of A ⟶ Y := TopCat.const (0 : I)
    let j := pushout.inl i f
    let k := pushout.inr i f
    j 0 = j 1 ∧ k 0 ≠ k 1 ∧ ∃ H : C(I × ↑(pushout i f), ℝ),
      (∀ p, H (0, p) = 0) ∧ ∀ t y, H (t, k y) = (t : ℝ) * (y : ℝ) := by
  intro X Y A i f j k
  let sq := IsPushout.of_hasPushout i f
  have e₀ : j 0 = k 0 := CategoryTheory.congr_fun sq.w (⟨0, by simp [A]⟩ : A)
  have e₁ : j 1 = k 0 := CategoryTheory.congr_fun sq.w (⟨1, by simp [A]⟩ : A)
  refine ⟨e₀.trans e₁.symm, (isEmbedding_inr_of_attachingSpace sq).injective.ne zero_ne_one, ?_⟩
  let h : C(I × I, ℝ) := ⟨fun p ↦ (p.1 : ℝ) * (p.2 : ℝ), by fun_prop⟩
  apply exists_homotopyExtension_of_isPushout sq (discrete_hep A) (ContinuousMap.const _ 0) h
  intro y; change 0 * (y : ℝ) = 0; exact zero_mul _

-- With no points attached, the range of the old leg still has extension for arbitrary targets.
example (X Y : TopCat.{u}) (f : TopCat.of (∅ : Set X) ⟶ Y) :
    Set.HasHomotopyExtensionProperty.{u, v}
      (range (pushout.inr (TopCat.ofHom (subtypeVal (∅ : Set X))) f)) := by
  apply hasHomotopyExtensionProperty_range_of_isPushout (X := X) (A := ∅) (f := f)
    (IsPushout.of_hasPushout (TopCat.ofHom (subtypeVal (∅ : Set X))) f)
  intro Z _ g h h₀
  exact ⟨g.comp ContinuousMap.snd, fun _ ↦ rfl, fun _ a ↦ a.2.elim⟩

end MathlibExtTest.AttachingSpaceExtension
