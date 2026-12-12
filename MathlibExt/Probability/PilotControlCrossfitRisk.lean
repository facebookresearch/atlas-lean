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
# Risk of independently piloted control scores

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan estimates an oracle mean with sampled values. The separate pilot, possibly dependent
control coordinates and exact penalty for random coefficients are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PilotControlCrossfitRisk
open Finset
variable {I X H : Type*} [Fintype I] [Fintype X] [Fintype H]

/-- **Correction made by centered controls.** For a finite evaluation outcome, subtract
this linear score from the raw response. The coefficients may depend on a separate pilot,
but not on the current evaluation outcome. The individual controls need not be independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan discusses finite sample averages. This contribution studies a linear adjustment with
independently learned coefficients. -/
noncomputable def correction (c : I → X → ℝ) (b : I → ℝ) (x : X) := ∑ i,b i*c i x

private def avg {Y : Type*} [Fintype Y] (p f : Y → ℝ) := ∑ y,p y*f y

private theorem scale_sum {Y : Type*} [Fintype Y] (p : Y → ℝ) (b : I → ℝ) (f : I → Y → ℝ) :
    avg p (fun y ↦ ∑ i,b i*f i y)=∑ i,b i*avg p (f i) := by
  unfold avg; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
  exact sum_congr rfl fun y _ ↦ mul_left_comm ..

/-- **Unbiased evaluation and exact pilot penalty.** On finite pilot and evaluation
spaces use a product probability law. Assume all controls have mean zero and that the
residual of the benchmark coefficients is orthogonal to every control. The adjusted
mean is unchanged. Excess squared error over the benchmark is the pilot average of the
control Gram quadratic form on the coefficient error. It vanishes precisely when the
prediction difference is zero on every pair of positive-mass pilot and evaluation points;
coefficient vectors themselves need not be identifiable when controls are redundant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan's variance expansion analyzes random samples. The pilot-oracle comparison, its normal
equations, and the equality test here are for a separate estimation procedure. -/
theorem crossfit (p : X → ℝ) (q : H → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ h, 0 ≤ q h)
    (norm : ∑ h, q h = 1) (y : X → ℝ) (c : I → X → ℝ) (a : I → ℝ) (b : H → I → ℝ)
    (center : ∀ i, (∑ x, p x * c i x) = 0) :
    let μ := ∑ x,p x*y x
    let R := fun x ↦ y x-μ-correction c a x
    let d := fun h i ↦ b h i-a i
    let G := fun i j ↦ ∑ x,p x*(c i x*c j x)
    let loss := ∑ h,q h*(∑ x,p x*(y x-μ-correction c (b h) x)^2)
    (∀ i,(∑ x,p x*(c i x*R x))=0) →
    (∑ h,q h*(∑ x,p x*(y x-correction c (b h) x)))=μ ∧
      loss-(∑ x,p x*(R x)^2)=(∑ h,q h*(∑ i,∑ j,d h i*d h j*G i j)) ∧
      (loss=(∑ x,p x*(R x)^2) ↔ ∀ h x,0 < q h → 0 < p x → correction c (d h) x=0) := by
  classical
  intro μ R d G loss orth
  have const (z : ℝ) : (∑ h,q h*z)=z := by rw [← sum_mul,norm,one_mul]
  have zero (v : I → ℝ) : (∑ x,p x*correction c v x)=0 := by
    change avg p (fun x ↦ ∑ i,v i*c i x)=0; rw [scale_sum]; simp [avg,center]
  have orth' h : (∑ x,p x*(correction c (d h) x*R x))=0 := by
    have t x : correction c (d h) x*R x=∑ i,d h i*(c i x*R x) := by
      unfold correction; rw [sum_mul]; apply sum_congr rfl; intro i _; ring
    simp_rw [t]; change avg p _=0; rw [scale_sum]; simp [avg,orth]
  have diff h x : correction c (d h) x=correction c (b h) x-correction c a x := by
    simp [correction,d,sub_mul,sum_sub_distrib]
  let e := fun h x ↦ correction c (d h) x
  have dec h : (∑ x,p x*(y x-μ-correction c (b h) x)^2)=
      (∑ x,p x*(R x)^2)+(∑ x,p x*(e h x)^2) := by
    have pt x : p x*(y x-μ-correction c (b h) x)^2=
        p x*(R x)^2+p x*(e h x)^2-2*(p x*(e h x*R x)) := by dsimp [e,R]; rw [diff]; ring
    simp_rw [pt,sum_sub_distrib,sum_add_distrib,← mul_sum]; rw [orth']; ring
  have gap : loss=(∑ x,p x*(R x)^2)+∑ h,q h*(∑ x,p x*(e h x)^2) := by
    dsimp only [loss]; simp_rw [dec,mul_add,sum_add_distrib,const]
  have gram h : (∑ x,p x*(e h x)^2)=∑ i,∑ j,d h i*d h j*G i j := by
    have t x : (e h x)^2=∑ i,d h i*(∑ j,d h j*(c i x*c j x)) := by
      dsimp [e,correction]; rw [sq,sum_mul]; apply sum_congr rfl; intro i _
      simp_rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    simp_rw [t]; change avg p _=_; rw [scale_sum]; apply sum_congr rfl; intro i _
    rw [scale_sum,mul_sum]; apply sum_congr rfl; intro j _; dsimp [avg,G]; ring
  have nn h x : 0 ≤ p x*(e h x)^2 := mul_nonneg (hp x) (sq_nonneg _)
  constructor
  · simp_rw [mul_sub,sum_sub_distrib,zero,sub_zero]; exact const μ
  refine ⟨by rw [gap,add_sub_cancel_left]; simp_rw [gram],?_⟩
  rw [gap]; constructor
  · intro eq h x qpos ppos
    have z : (∑ h,q h*(∑ x,p x*(e h x)^2))=0 := by linarith
    have h₁ := (sum_eq_zero_iff_of_nonneg (fun h _ ↦ mul_nonneg (hq h)
      (sum_nonneg (fun x _ ↦ nn h x)))).mp z h (mem_univ _)
    have h₂ := (sum_eq_zero_iff_of_nonneg (fun x _ ↦ nn h x)).mp
      ((mul_eq_zero.mp h₁).resolve_left qpos.ne') x (mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h₂).resolve_left ppos.ne')
  · intro h; suffices (∑ j,q j*(∑ x,p x*(e j x)^2))=0 by rw [this,add_zero]
    apply sum_eq_zero; intro j _; by_cases qz : q j=0; · simp [qz]
    suffices (∑ x,p x*(e j x)^2)=0 by rw [this,mul_zero]
    apply sum_eq_zero; intro x _; by_cases pz : p x=0; · simp [pz]
    simp [e,h j x (lt_of_le_of_ne (hq j) (Ne.symm qz)) (lt_of_le_of_ne (hp x) (Ne.symm pz))]

end MathlibExt.Probability.PilotControlCrossfitRisk
