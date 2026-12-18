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
# Clock dependence in product-walk observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3, tensor product walks, pp. 106–107. Vadhan describes independent walks on a tensor product.
The hidden correlated update model and classification of indistinguishable clocks are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CoupledProductWalkClockFibers
open Finset

/-- **Transition weight when an update clock is inactive.** The coordinate stays at
its initial site with weight one and all other destinations have weight zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3, tensor product walks, pp. 106–107. Vadhan describes transitions on product spaces. The
inactive coordinate convention for the clock experiment is defined here. -/
def stay {I : Type*} [DecidableEq I] (i j : I) : ℝ := if i=j then 1 else 0

/-- **One-step endpoint table for a pair of walks with dependent activation flags.**
The marginal activation probabilities are $a,b$ and their joint activation probability
is $c$. A disabled coordinate stays put. Given the flags, active coordinates move
independently according to their own row kernels. Genuine flag laws require all four
mixture coefficients to be nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3, tensor product walks, pp. 106–107. Vadhan describes tensor walks using independent moves.
This version with a common activation law is defined here. -/
def joint {I J : Type*} [DecidableEq I] [DecidableEq J] (P : I → I → ℝ) (Q : J → J → ℝ)
    (a b c : ℝ) (i k : I) (j l : J) := (1-a-b+c)*stay i k*stay j l+
      (a-c)*P i k*stay j l+(b-c)*stay i k*Q j l+c*P i k*Q j l

private theorem delta {T : Type*} [Fintype T] [DecidableEq T] (i : T) :
    (∑ j,stay i j)=1 := by simp [stay]

/-- **A pair of occasionally moving coordinates identifies a normalized clock interaction.**
On finite coordinate state sets, both candidate pairs have row sums one and nonzero marginal
activation rates. Each reference coordinate has an off-diagonal move of nonzero weight. All
joint endpoint probabilities agree precisely when the lazy marginal transition tables agree and
the ratio of the simultaneous activation rate to the product of the two individual rates agrees.
Individual clocks need not be observable, since active kernels can hold. The identity extends
algebraically to signed entries satisfying the same row sums.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3, tensor product walks, pp. 106–107. Vadhan studies product walks. The identifiable clock
ratio for a correlated activation mechanism is derived here. -/
theorem fibers {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P U : I → I → ℝ) (Q V : J → J → ℝ) (a b c A B C : ℝ)
    (rp : ∀ i, (∑ j, P i j) = 1) (ru : ∀ i, (∑ j, U i j) = 1)
    (rq : ∀ i, (∑ j, Q i j) = 1) (rv : ∀ i, (∑ j, V i j) = 1)
    (nz : a ≠ 0 ∧ b ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0)
    (move : ∃ i k, i ≠ k ∧ P i k ≠ 0) (step : ∃ j l, j ≠ l ∧ Q j l ≠ 0) :
    (∀ i k j l,joint P Q a b c i k j l=joint U V A B C i k j l) ↔
      (∀ i k,a*(P i k-(if i=k then 1 else 0))=A*(U i k-(if i=k then 1 else 0))) ∧
      (∀ j l,b*(Q j l-(if j=l then 1 else 0))=B*(V j l-(if j=l then 1 else 0))) ∧
      c/(a*b)=C/(A*B) := by
  obtain ⟨i₀,k₀,ik,px⟩ := move; obtain ⟨j₀,l₀,jl,qy⟩ := step
  have left (P : I → I → ℝ) (Q : J → J → ℝ) (a b c : ℝ) i k j (q1 : ∀ j,(∑ l,Q j l)=1) :
      (∑ l,joint P Q a b c i k j l)=stay i k+a*(P i k-stay i k) := by
    simp only [joint,sum_add_distrib,← mul_sum,delta,q1]; ring
  have right (P : I → I → ℝ) (Q : J → J → ℝ) (a b c : ℝ) i j l (p1 : ∀ i,(∑ k,P i k)=1) :
      (∑ k,joint P Q a b c i k j l)=stay j l+b*(Q j l-stay j l) := by
    simp only [joint,sum_add_distrib,← sum_mul,← mul_sum,delta,p1]; ring
  constructor
  · intro obs
    have x i k : a*(P i k-stay i k)=A*(U i k-stay i k) := by
      have h := sum_congr (s₁ := univ) rfl (fun l _ ↦ obs i k j₀ l)
      rw [left _ _ _ _ _ _ _ _ rq,left _ _ _ _ _ _ _ _ rv] at h; linarith only [h]
    have y j l : b*(Q j l-stay j l)=B*(V j l-stay j l) := by
      have h := sum_congr (s₁ := univ) rfl (fun k _ ↦ obs i₀ k j l)
      rw [right _ _ _ _ _ _ _ _ rp,right _ _ _ _ _ _ _ _ ru] at h; linarith only [h]
    refine ⟨x,y,?_⟩
    apply (div_eq_div_iff (mul_ne_zero nz.1 nz.2.1) (mul_ne_zero nz.2.2.1 nz.2.2.2)).mpr
    have e := obs i₀ k₀ j₀ l₀; have l := x i₀ k₀; have r := y j₀ l₀
    simp only [joint,stay,ik,jl,ite_false,mul_zero,zero_mul,zero_add,sub_zero] at e l r
    apply mul_right_cancel₀ (mul_ne_zero px qy)
    linear_combination A*B*e-C*B*V j₀ l₀*l-C*a*P i₀ k₀*r
  · rintro ⟨x,y,z⟩ i k j l
    let X := P i k-stay i k; let Y := Q j l-stay j l
    let W := U i k-stay i k; let Z := V j l-stay j l
    have ex : a*X=A*W := x i k; have ey : b*Y=B*Z := y j l
    have e := (div_eq_div_iff (mul_ne_zero nz.1 nz.2.1) (mul_ne_zero nz.2.2.1 nz.2.2.2)).mp z
    have corr : c*X*Y=C*W*Z := by
      apply mul_left_cancel₀ (mul_ne_zero nz.2.2.1 nz.2.2.2)
      linear_combination X*Y*e+C*b*Y*ex+C*A*W*ey
    dsimp only [X,Y,W,Z] at corr ex ey; unfold joint
    linear_combination corr+stay j l*ex+stay i k*ey

end MathlibExt.Probability.CoupledProductWalkClockFibers
