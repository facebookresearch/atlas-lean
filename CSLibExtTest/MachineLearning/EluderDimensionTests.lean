/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.EluderDimension
import Mathlib.Tactic.NormNum

/-!
# Tests for the Eluder dimension

The empty list is admissible at every tolerance. On one action with the feature `1 ∈ ℝ¹` and the
class of the two functions `0` and `1`, with parameters `0` and `1`, all the hypotheses of the
linear bound hold with `L = S = 1`: the action alone is `1/2`-independent of the empty list, so
the `1/2`-Eluder dimension is at least `1`, while the action repeated is dependent on
its first copy, so no admissible list has two elements, at any tolerance. The linear bound
then gives finiteness at every positive tolerance and the `O(d log(1/ε))` bound for this class.
-/

namespace CSLibExtTest.MachineLearning.EluderDimension

open Cslib.MachineLearning.EluderDimension
open scoped Topology

/-- The empty list is admissible at every tolerance. -/
example {A : Type} (F : Set (A → ℝ)) (ε : ℝ) : Admissible F ε [] :=
  ⟨ε, le_rfl, fun i ↦ i.elim0⟩

/-- The feature `1 ∈ ℝ¹` of the one action. -/
noncomputable def oneFeature : Unit → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ EuclideanSpace.single 0 1

/-- The class of the two functions `0` and `1`. -/
def zeroOrOne : Set (Unit → ℝ) := {fun _ ↦ 0, fun _ ↦ 1}

theorem norm_oneFeature_le (a : Unit) : ‖oneFeature a‖ ≤ 1 := by
  simp [oneFeature]

theorem zeroOrOne_linear : ∀ f ∈ zeroOrOne, ∃ ρ : EuclideanSpace ℝ (Fin 1),
    ‖ρ‖ ≤ 1 ∧ ∀ a, f a = inner ℝ (oneFeature a) ρ := by
  intro f hf
  rcases hf with rfl | rfl
  · exact ⟨0, by simp, fun _ ↦ by simp⟩
  · exact ⟨EuclideanSpace.single 0 1, by simp, fun _ ↦ by
      simp [oneFeature]⟩

/-- The action alone is admissible at `1/2`: the functions `1` and `0` agree on the empty list and
differ by `1 > 1/2` at the action. -/
theorem admissible_singleton : Admissible zeroOrOne (1 / 2) [()] := by
  refine ⟨1 / 2, le_rfl, fun i ↦ ?_⟩
  have hi : i.val = 0 := by
    have := i.isLt
    simp only [List.length_singleton] at this
    omega
  intro hdep
  rw [hi] at hdep
  have := hdep (fun _ ↦ 1) (by simp [zeroOrOne]) (fun _ ↦ 0) (by simp [zeroOrOne])
    (by norm_num)
  norm_num at this

/-- So the `1/2`-Eluder dimension is at least `1`. -/
example : 1 ≤ eluderDimension zeroOrOne (1 / 2) :=
  le_sSup ⟨[()], admissible_singleton, by simp⟩

/-- At any tolerance `ε`, no admissible list has two elements: the action repeated is dependent on
its first copy, as `√((f () - g ())²) = |f () - g ()|`. -/
example {ε : ℝ} (xs : List Unit) (hxs : Admissible zeroOrOne ε xs) :
    xs.length ≤ 1 := by
  obtain ⟨ε', hεε', hind⟩ := hxs
  by_contra h
  push Not at h
  apply hind ⟨1, h⟩
  intro f _ g _ hfg
  have htake : xs.take 1 = [()] := by
    obtain ⟨u, ys, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < xs.length)
    simp
  rw [htake] at hfg
  simpa [Real.sqrt_sq_eq_abs] using hfg

/-- All the hypotheses of the linear bound hold with `d = 1` and `L = S = 1`: the Eluder dimension
of this class is finite at every positive tolerance and `O(log(1/ε))`. -/
example : ∃ C : ℝ, 0 < C ∧ (∀ ε : ℝ, 0 < ε → eluderDimension zeroOrOne ε < ⊤) ∧
    Asymptotics.IsBigOWith C (𝓝[>] (0 : ℝ))
      (fun ε : ℝ ↦ ((eluderDimension zeroOrOne ε).toNat : ℝ))
      (fun ε : ℝ ↦ ((1 : ℕ) : ℝ) * Real.log (1 / ε)) := by
  obtain ⟨C, hC, h⟩ := eluderDimension_linear 1 1 zero_le_one zero_le_one
  exact ⟨C, hC, h Unit 1 oneFeature zeroOrOne norm_oneFeature_le zeroOrOne_linear⟩

end CSLibExtTest.MachineLearning.EluderDimension
