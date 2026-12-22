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
# Covariance from swapping pilot and evaluation roles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second-moment analysis, pp.
68–69. Vadhan estimates means by sampling and analyzes second moments of averages. The reciprocal
pilot estimator and its exact risk are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReciprocalPilotReuseRisk
open Finset
variable {I : Type*} [Fintype I]

/-- **Estimate on one observation using the other as pilot.** From a finite law
sample independent observations $x,y$. Use the coefficient learned at $y$ to correct
the evaluation at $x$ with a control of known mean zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second-moment analysis, pp.
68–69. Vadhan estimates a finite mean by sampling. The pilot-dependent coefficient times a
centered control is specified here. -/
def adjusted (f b c : I → ℝ) (x y : I) := f x-b y*c x

/-- **Exact covariance of reciprocal pilot evaluations.** Take two independent
draws from the same finite probability law; exchange their pilot and evaluation roles
and average the two adjusted estimates. The average remains unbiased. Its mean-square
error is half the single adjusted evaluation risk plus half the square of the pilot's
covariance with the centered control. Thus it matches the risk of averaging two fully
independent pilot/evaluation pairs exactly when that covariance is zero. Arbitrary real
coefficient rules are allowed; the identities also hold for normalized signed weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second-moment analysis, pp.
68–69. Vadhan studies finite sampling averages and their second moments. The reciprocal pilot
covariance and exact risk comparison are proved here. -/
theorem reuse (p f b c : I → ℝ) (unit : ∑ i, p i = 1) (center : ∑ i, p i * c i = 0) :
    let E := fun (g : I → ℝ) ↦ ∑ i,p i*g i
    let P := fun (g : I → I → ℝ) ↦ ∑ i,∑ j,p i*p j*g i j
    let μ := E f; let u := fun i j ↦ adjusted f b c i j-μ
    let avg := fun i j ↦ (adjusted f b c i j+adjusted f b c j i)/2
    let R := P (fun i j ↦ (u i j)^2); let C := E (fun i ↦ b i*c i)
    P avg=μ ∧ P (fun i j ↦ u i j*u j i)=C^2 ∧ P (fun i j ↦ (avg i j-μ)^2)=(R+C^2)/2 ∧
      (P (fun i j ↦ (avg i j-μ)^2)=R/2 ↔ C=0) := by
  intro E P μ u avg R C
  have sep (g h : I → ℝ) : P (fun i j ↦ g i*h j)=E g*E h := by
    dsimp [P,E]; simp_rw [show ∀ i j,p i*p j*(g i*h j)=(p i*g i)*(p j*h j) by intros; ring,
      ← mul_sum,← sum_mul]
  have add (g h : I → I → ℝ) : P (fun i j ↦ g i j+h i j)=P g+P h := by
    dsimp [P]; simp_rw [mul_add,sum_add_distrib]
  have sub (g h : I → I → ℝ) : P (fun i j ↦ g i j-h i j)=P g-P h := by
    dsimp [P]; simp_rw [mul_sub,sum_sub_distrib]
  have scale (z : ℝ) (g : I → I → ℝ) : P (fun i j ↦ z*g i j)=z*P g := by
    dsimp [P]; simp_rw [mul_left_comm (p _*p _) z _,← mul_sum]
  have sym (g : I → I → ℝ) : P (fun i j ↦ g j i)=P g := by
    dsimp [P]; rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  let y := fun i ↦ f i-μ
  have ey : E y=0 := by
    dsimp [E,y]; simp_rw [mul_sub,sum_sub_distrib,← sum_mul,unit]; change μ-1*μ=0; ring
  have ec : E c=0 := center
  have mono : P (adjusted f b c)=μ := by
    have each i j : adjusted f b c i j=f i*1-c i*b j := by dsimp [adjusted]; ring
    simp_rw [show adjusted f b c=(fun i j ↦ f i*1-c i*b j) from
      funext fun i ↦ funext (each i),sub,sep,ec]
    simp [E,unit,μ]
  have am : P avg=μ := by
    have split i j : avg i j=(1/2:ℝ)*(adjusted f b c i j+adjusted f b c j i) := by dsimp [avg]; ring
    change P (fun i j ↦ avg i j)=_; simp_rw [split]; rw [scale,add,sym (adjusted f b c),mono]; ring
  have cross : P (fun i j ↦ u i j*u j i)=C^2 := by
    have expand i j : u i j*u j i=y i*y j-(y i*b i)*c j-c i*(y j*b j)+(b i*c i)*(b j*c j) := by
      dsimp [u,y,adjusted]; ring
    simp_rw [expand,add,sub,sep,ey,ec]; change _=C^2; dsimp [C]; ring
  have variance : P (fun i j ↦ (avg i j-μ)^2)=(R+C^2)/2 := by
    have pt i j : (avg i j-μ)^2=(1/4:ℝ)*((u i j)^2+2*(u i j*u j i)+(u j i)^2) := by
      dsimp [avg,u]; ring
    simp_rw [pt,scale,add]; rw [scale,cross,sym (fun i j ↦ (u i j)^2)]; change _=(R+C^2)/2; ring
  refine ⟨am,cross,variance,?_⟩; rw [variance]; constructor
  · intro eq; have h : C^2=0 := by linarith
    exact sq_eq_zero_iff.mp h
  · rintro z; rw [z]; ring

end MathlibExt.Probability.ReciprocalPilotReuseRisk
