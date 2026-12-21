/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Transfer calibration for a signed frequency sketch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, signed-counter construction, p. 76. Vadhan describes a signed counter for a
stream frequency moment. The correlated-sign detector and finite intervention inverse are derived
here.
-/

@[expose] public section
namespace MathlibExt.Probability.CorrelatedSketchTransferCalibration
open Finset

/-- **Affine readout of a sign sketch with one common off-diagonal correlation.**
Each sign has square one and any two different signs have mean product $r$. For
frequency vector $x$, expand the expected square of the signed sum. Its readout
has gain $g$ and additive floor $b$. Signed frequency updates are permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, signed-counter construction, p. 76. Vadhan uses squared signed counters for
frequency moments. This exchangeably correlated readout with an uncalibrated detector is defined
here. -/
def energy {I : Type*} [Fintype I] (r g b : ℝ) (x : I → ℝ) :=
  b+g*((1-r)*(∑ i,x i^2)+r*(∑ i,x i)^2)

/-- **One balanced transfer separates common sign correlation from original frequencies.**
Use two distinct named keys, positive gain, and a nonsingular correlation matrix:
$r\ne1$ and the all-ones eigenvalue is nonzero. Read the baseline, all unit insertions,
a double insertion at the first key, and a transfer from the second key to the first.
A competing detector agreeing on this finite design has the same gain, correlation,
frequency at every key and floor. Integrality, known total load and zero floor are
not needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, signed-counter construction, p. 76. Vadhan sketches a stream using random
signs. The transfer experiment for calibration of sign correlations, score gain and load vector
is derived here. -/
theorem identify {I : Type*} [Fintype I] [DecidableEq I] (i j : I) (diff : i ≠ j)
    (x y : I → ℝ) (r g b R G B : ℝ) (gain : 0 < g) (contrast : r ≠ 1)
    (bulk : 1 + ((Fintype.card I : ℝ) - 1) * r ≠ 0) :
    let hit := fun k t l ↦ if l=k then (t:ℝ) else 0
    let probe := fun z ↦ energy r g b (fun l ↦ x l+z l)=energy R G B (fun l ↦ y l+z l)
    (probe (fun _ ↦ 0) ∧ (∀ k,probe (hit k 1)) ∧ probe (hit i 2) ∧
      probe (fun l ↦ hit i 1 l+hit j (-1) l)) ↔ r=R ∧ g=G ∧ x=y ∧ b=B := by
  classical
  intro hit probe
  let S := fun z : I → ℝ ↦ ∑ l,z l
  let L := fun z r k ↦ (1-r)*z k+r*S z
  have inc (z : I → ℝ) u v c k t : energy u v c (fun l ↦ z l+hit k t l)=
      energy u v c z+v*(2*t*L z u k+t^2) := by
    have lin : (∑ l,(z l+hit k t l))=S z+t := by simp [S,hit,sum_add_distrib]
    have sq : (∑ l,(z l+hit k t l)^2)=(∑ l,z l^2)+(2*t*z k+t^2) := by
      have each l : (z l+hit k t l)^2=z l^2+(if l=k then 2*t*z l+t^2 else 0) := by
        by_cases h : l=k <;> simp [hit,h]; ring
      simp_rw [each]; rw [sum_add_distrib]; simp
    dsimp only [energy]; rw [lin,sq]; dsimp [L,S]; ring
  have tr (z : I → ℝ) u v c : energy u v c (fun l ↦ z l+(hit i 1 l+hit j (-1) l))=
      energy u v c z+2*v*((L z u i-L z u j)+(1-u)) := by
    simp_rw [←add_assoc]; rw [inc,inc]
    have sum : S (fun l ↦ z l+hit i 1 l)=S z+1 := by simp [S,hit,sum_add_distrib]
    dsimp only [L]; rw [sum]; dsimp only [hit]; rw [ite_eq_right diff.symm]; ring
  constructor
  · rintro ⟨zero,one,two,move⟩
    have z : energy r g b x=energy R G B y := by simpa [probe] using zero
    have first k := one k; dsimp only [probe] at first two move
    simp_rw [inc] at first two; rw [tr,tr] at move
    have gg : g=G := by linear_combination (two-2*first i+z)/2
    subst G
    have slope k : L x r k=L y R k := by
      apply mul_left_cancel₀ gain.ne'; linear_combination (first k-z)/2
    have rate : r=R := by
      apply mul_left_cancel₀ gain.ne'; linear_combination -(move-z)/2+g*slope i-g*slope j
    subst R
    have sum := sum_congr (s₁ := (univ : Finset I)) rfl (fun k _ ↦ slope k)
    dsimp only [L] at sum
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at sum
    have total : S x=S y := by
      apply mul_left_cancel₀ bulk; dsimp only [S] at *; linear_combination sum
    have word : x=y := by
      funext k; have e := slope k; dsimp only [L] at e; rw [total] at e
      exact mul_left_cancel₀ (sub_ne_zero.mpr contrast.symm) (add_right_cancel e)
    subst y; exact ⟨rfl,rfl,rfl,by dsimp [energy] at z; linarith only [z]⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨rfl,fun _ ↦ rfl,rfl,rfl⟩

end MathlibExt.Probability.CorrelatedSketchTransferCalibration
