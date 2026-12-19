/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.MultitypeFinalSize
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the multitype final-size map

With one susceptible and one infected class the map is `w ↦ 1 - e^{-r w}`, the classical
final-size map, and the next-generation matrix is `r`. A susceptible class with no individuals
contributes nothing. Without the assumption that an empty class has zero reproduction numbers,
the map can exceed its linearization: with `s₀ = (1, 0)` and reproduction numbers `1` and `-1`,
`G = 0` while `F(1) = 1 - e^{-1} > 0`.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.MultitypeFinalSize

open Domains.Biology.Epidemiology.MultitypeFinalSize

/-- One susceptible class and one infected class: the classical final-size map. -/
example (r w : ℝ) :
    finalSizeMap (fun _ : Unit => (1 : ℝ)) (fun _ _ : Unit => r) (fun _ _ => 1) (fun _ => w) () =
      1 - Real.exp (-(r * w)) := by
  simp [finalSizeMap]

/-- One susceptible class and one infected class: the next-generation matrix is `r`. -/
example (r : ℝ) :
    nextGenerationMatrix (fun _ _ : Unit => r) (fun _ _ => (1 : ℝ)) () () = r := by
  simp [nextGenerationMatrix]

/-- An empty susceptible class contributes nothing to the map. -/
example (r r' w : ℝ) :
    finalSizeMap ![1, 0] (fun j (_ : Unit) => ![r, r'] j) (fun _ _ => 1) (fun _ => w) () =
      1 - Real.exp (-(r * w)) := by
  simp [finalSizeMap, Fin.sum_univ_two]

/-- The bound `v⁰` of two susceptible classes sending all cases to one infected class is `1`. -/
example : finalSizeBound ![(1 : ℝ) / 3, 2 / 3] (fun _ (_ : Unit) => 1) () = 1 := by
  simp [finalSizeBound, Fin.sum_univ_two]
  norm_num

/-- On the positive cone the map takes values between `0` and `v⁰`. -/
example {X Y : Type*} [Fintype X] [Fintype Y] {s₀ : X → ℝ} {R p : X → Y → ℝ}
    (hs₀ : ∀ j, 0 ≤ s₀ j) (hR : ∀ j i, 0 ≤ R j i) (hp : ∀ j k, 0 ≤ p j k) {w : Y → ℝ}
    (hw : 0 ≤ w) :
    0 ≤ finalSizeMap s₀ R p w ∧ finalSizeMap s₀ R p w ≤ finalSizeBound s₀ p :=
  ⟨finalSizeMap_nonneg hs₀ hR hp hw, finalSizeMap_le_finalSizeBound hs₀ hp w⟩

/-- Without the assumption that an empty class has zero reproduction numbers, `F(w) ≤ G w`
fails: here `G = 0` but `F(1) = 1 - e^{-1} > 0`. -/
example :
    ¬ finalSizeMap ![1, 0] (fun j (_ : Unit) => ![(1 : ℝ), -1] j) (fun _ _ => 1) (fun _ => 1) ≤
      (nextGenerationMatrix (fun j (_ : Unit) => ![(1 : ℝ), -1] j) (fun _ _ => 1)).mulVec
        (fun _ => 1) := by
  intro h
  have h1 := h ()
  simp [finalSizeMap, nextGenerationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
  norm_num at h1

end DomainsTest.Biology.Epidemiology.MultitypeFinalSize
