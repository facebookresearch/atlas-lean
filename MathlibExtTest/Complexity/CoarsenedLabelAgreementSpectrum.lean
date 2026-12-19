/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CoarsenedLabelAgreementSpectrum
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → Fin 3) (q : Fin 3 → Bool) :=
  (coarsened_label_agreement_spectrum f q (-1) (by norm_num)).2.2

/-- Sum over the one-coordinate cube. -/
private theorem sum_cube_one (g : BoolCube 1 → ℝ) :
    ∑ y, g y = g (fun _ => true) + g (fun _ => false) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]; rfl

/-- Average over the one-coordinate cube. -/
private theorem expect_cube_one (g : BoolCube 1 → ℝ) :
    𝔼 x, g x = (g (fun _ => true) + g (fun _ => false)) / 2 := by
  rw [Finset.expect_eq_sum_div_card, sum_cube_one]; simp

/-- A one-bit label `x ↦ x 0` merged into a single class: fine agreement `(1 + ρ)/2`, coarse
agreement `1`, and gain `(1 - ρ)/2`, read off from the theorem's gain formula. -/
theorem oneBit_constant (ρ : ℝ) :
    let K := fun x y : BoolCube 1 => ∏ i,(1+ρ*cubeVal (x i)*cubeVal (y i))/2
    (𝔼 x,∑ y,K x y*(if x 0=y 0 then (1:ℝ) else 0)) = (1+ρ)/2 ∧
    (𝔼 x,∑ y,K x y*(if (fun _ : Bool => ()) (x 0)=(fun _ : Bool => ()) (y 0) then (1:ℝ) else 0))
      = 1 ∧
    (𝔼 x,∑ y,K x y*(if x 0≠y 0 ∧ (fun _ : Bool => ()) (x 0)=(fun _ : Bool => ()) (y 0)
      then (1:ℝ) else 0)) = (1-ρ)/2 := by
  intro K
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [K, expect_cube_one, sum_cube_one, Fin.prod_univ_one, cubeVal] <;> norm_num <;> ring

/-- The gain conjunct of the theorem for the one-bit label merged into one class. -/
theorem oneBit_gain (ρ : ℝ) (hr : |ρ| ≤ 1) :
    let K := fun x y : BoolCube 1 => ∏ i,(1+ρ*cubeVal (x i)*cubeVal (y i))/2
    (𝔼 x,∑ y,K x y*(if (fun _ : Bool => ()) (x 0)=(fun _ : Bool => ()) (y 0) then (1:ℝ) else 0)) -
      (𝔼 x,∑ y,K x y*(if x 0=y 0 then (1:ℝ) else 0)) = (1-ρ)/2 := by
  have h := (coarsened_label_agreement_spectrum (fun x : BoolCube 1 => x 0)
    (fun _ : Bool => ()) ρ hr).2.1
  have e := (oneBit_constant ρ).2.2
  exact h.trans e

/-- The spectral side of the theorem for the one-bit label: the level sum equals `(1 + ρ)/2`. -/
example (ρ : ℝ) (hr : |ρ| ≤ 1) :
    (∑ S : Finset (Fin 1), ρ^S.card * ∑ l : Bool,
      (boolFourierCoeff 1 (fun x => if x 0 = l then (1:ℝ) else 0) S)^2) = (1+ρ)/2 :=
  (coarsened_label_agreement_spectrum (fun x : BoolCube 1 => x 0)
    (fun _ : Bool => ()) ρ hr).1.symm.trans (oneBit_constant ρ).1

-- `ρ = -1`: the odd level gives fine agreement `0`, so the gain is `1`.
example : let K := fun x y : BoolCube 1 => ∏ i,(1+(-1)*cubeVal (x i)*cubeVal (y i))/2
    (𝔼 x,∑ y,K x y*(if (fun _ : Bool => ()) (x 0)=(fun _ : Bool => ()) (y 0) then (1:ℝ) else 0)) -
      (𝔼 x,∑ y,K x y*(if x 0=y 0 then (1:ℝ) else 0)) = 1 := by
  have := oneBit_gain (-1) (by norm_num); norm_num at this ⊢; exact this

-- `ρ = 0`: the gain is `1/2`; already-equal pairs (probability `1/2`) are not counted.
example : let K := fun x y : BoolCube 1 => ∏ i,(1+0*cubeVal (x i)*cubeVal (y i))/2
    (𝔼 x,∑ y,K x y*(if (fun _ : Bool => ()) (x 0)=(fun _ : Bool => ()) (y 0) then (1:ℝ) else 0)) -
      (𝔼 x,∑ y,K x y*(if x 0=y 0 then (1:ℝ) else 0)) = 1/2 := by
  have := oneBit_gain 0 (by norm_num); norm_num at this ⊢; exact this

-- Identity relabelling: zero gain for every admissible `ρ`.
example (ρ : ℝ) (hr : |ρ| ≤ 1) :
    let K := fun x y : BoolCube 1 => ∏ i,(1+ρ*cubeVal (x i)*cubeVal (y i))/2
    (𝔼 x,∑ y,K x y*(if id (x 0)=id (y 0) then (1:ℝ) else 0)) -
      (𝔼 x,∑ y,K x y*(if x 0=y 0 then (1:ℝ) else 0)) = 0 := by
  have h := (coarsened_label_agreement_spectrum (fun x : BoolCube 1 => x 0) id ρ hr).2.1
  intro K; exact h.trans (by simp)
