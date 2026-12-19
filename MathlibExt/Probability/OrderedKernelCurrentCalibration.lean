/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identifying update order from two-step currents

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk matrices, pp. 35–37. Vadhan studies walk matrices. The two-order mixture and
calibration from stationary currents are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OrderedKernelCurrentCalibration
open Finset
variable {I : Type*} [Fintype I]

/-- **Traffic of two ordered updates.** Weight the starting state and sum the
products of transition entries over intermediate states. For stochastic rows and
stationary initial law these are ordered endpoint probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk matrices, pp. 35–37. Vadhan uses finite transition matrices. Here the two
successive updates need not be identical. -/
noncomputable def traffic (w : I → ℝ) (P Q : I → I → ℝ) (i j : I) :=
  ∑ k,w i * P i k * Q k j

/-- **Update-order identification and least-squares current fit.** Assume each
update separately balances the same weights. Mixing the two update orders with weight
$t$ multiplies the forward-minus-reverse traffic by $2t-1$. The weight is identifiable
exactly when the two traffic tables differ. Given arbitrary current observations and a
nonzero order contrast, the displayed unconstrained fit uniquely minimizes squared
residuals, with a precise quadratic excess. Mixture probabilities use $0\le t\le1$;
the algebraic fit is over the full real line and need not lie in that interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk matrices, pp. 35–37. Vadhan describes finite walk transitions. The mixed
update orders and recovery from possibly inconsistent currents are proved here. -/
theorem calibrate (w : I → ℝ) (P Q : I → I → ℝ)
    (p : ∀ i j, w i * P i j = w j * P j i) (q : ∀ i j, w i * Q i j = w j * Q j i) :
    let A := traffic w P Q; let B := traffic w Q P
    let C := fun i j ↦ A i j-B i j
    let mix := fun (t : ℝ) i j ↦ t*A i j+(1-t)*B i j
    let norm := ∑ i,∑ j,(C i j)^2
    (∀ i j,A i j=B j i) ∧ (∀ t i j,mix t i j-mix t j i=(2*t-1)*C i j) ∧
      (∀ s t,mix s=mix t ↔ s=t ∨ A=B) ∧ ∀ Y : I → I → ℝ, A≠B →
        let h := (1+(∑ i,∑ j,C i j*Y i j)/norm)/2
        let err := fun t ↦ ∑ i,∑ j,(mix t i j-mix t j i-Y i j)^2
        0<norm ∧ (∀ t,err t=err h+4*norm*(t-h)^2) ∧ ∀ t,err t≤err h ↔ t=h := by
  intro A B C mix norm
  have rev i j : A i j=B j i := by
    apply sum_congr rfl; intro k _; rw [p i k,q j k]; ring
  have current t i j : mix t i j-mix t j i=(2*t-1)*C i j := by
    dsimp only [mix,C]; rw [rev j i,← rev i j]; ring
  have unique s t : mix s=mix t ↔ s=t ∨ A=B := by
    constructor
    · intro e; by_cases h : s=t; · exact Or.inl h
      right; funext i j; have z := congrFun (congrFun e i) j
      have prod : (s-t)*(A i j-B i j)=0 := by dsimp only [mix] at z; linarith only [z]
      exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr h))
    · rintro (rfl|eq); · rfl
      funext i j; dsimp only [mix]; rw [eq]; ring
  refine ⟨rev,current,unique,?_⟩; intro Y diff h err
  have nn i : 0≤∑ j,(C i j)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have pos : 0<norm := by
    apply lt_of_le_of_ne (sum_nonneg fun i _ ↦ nn i); intro ze; apply diff; funext i j
    have zr := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn i)).mp ze.symm i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ sq_nonneg (C i j))).mp zr j (mem_univ _)))
  let dot := ∑ i,∑ j,C i j*Y i j
  have normal : (2*h-1)*norm=dot := by dsimp only [h,dot]; field_simp [pos.ne']; ring
  have quad t : err t=(2*t-1)^2*norm-2*(2*t-1)*dot+∑ i,∑ j,(Y i j)^2 := by
    have cell i j : (mix t i j-mix t j i-Y i j)^2=
        (2*t-1)^2*(C i j)^2-2*(2*t-1)*(C i j*Y i j)+(Y i j)^2 := by rw [current]; ring
    dsimp only [err,norm,dot]; simp_rw [cell,sum_add_distrib,sum_sub_distrib,← mul_sum]
  have gap t : err t=err h+4*norm*(t-h)^2 := by rw [quad,quad,← normal]; ring
  refine ⟨pos,gap,?_⟩; intro t; rw [gap t]; constructor
  · intro small; by_contra bad; have hp := mul_pos (mul_pos (by norm_num : (0:ℝ)<4) pos)
          (sq_pos_of_ne_zero (sub_ne_zero.mpr bad)); linarith
  · rintro rfl; simp

end MathlibExt.Probability.OrderedKernelCurrentCalibration
