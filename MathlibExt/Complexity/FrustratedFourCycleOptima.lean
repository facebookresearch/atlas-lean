/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Finset
open scoped RealInnerProductSpace BigOperators

/-- **The signed four-cycle separates Boolean assignments from unit-vector assignments.**
Require agreement on the edges $01,12,23$ and disagreement on $30$, giving all four
constraints equal weight. The optimal Boolean score is $3/4$. In the vector relaxation,
a signed edge of sign $s$ earns $(1+s\langle u,v\rangle)/2$ for unit vectors $u,v$.
The largest possible relaxed score is $1/2+\sqrt2/4$: it bounds every real inner-product
space and is attained already in the Euclidean plane.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.35(a–c), p. 379, which asks for the Boolean and vector
optima of the signed four-cycle and their connection to the Max-E2-Lin approximation gap. Both
optima of this instance and a planar attaining assignment are proved here, not an approximation
guarantee for every instance. -/
theorem frustrated_four_cycle_optima :
    let B := fun a b c d : Bool => ((if a=b then (1:ℝ) else 0)+(if b=c then 1 else 0)+
      (if c=d then 1 else 0)+(if d≠a then 1 else 0))/4
    let M := 1/2+sqrt 2/4
    (∀ a b c d, B a b c d ≤ 3/4) ∧ (∃ a b c d, B a b c d = 3/4) ∧
      (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a b c d : V),
        ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → ‖d‖ = 1 →
          1/2 + (⟪a,b⟫ + ⟪b,c⟫ + ⟪c,d⟫ - ⟪d,a⟫)/8 ≤ M) ∧
      ∃ a b c d : EuclideanSpace ℝ (Fin 2), ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ ‖d‖ = 1 ∧
        1/2 + (⟪a,b⟫ + ⟪b,c⟫ + ⟪c,d⟫ - ⟪d,a⟫)/8 = M := by
  intro B M; refine ⟨?_,⟨true,true,true,true,by norm_num [B]⟩,?_,?_⟩
  · intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> norm_num [B]
  · intro V _ _ a b c d ha hb hc hd
    have L := real_inner_le_norm (a+c) b; have R := real_inner_le_norm (c-a) d
    rw [inner_add_left,hb,mul_one,real_inner_comm b c] at L
    rw [inner_sub_left,hd,mul_one,real_inner_comm d a] at R
    have sq : ‖a+c‖^2+‖c-a‖^2=4 := by
      rw [norm_add_sq_real,norm_sub_sq_real,ha,hc,real_inner_comm a c]; ring
    have tot : ‖a+c‖+‖c-a‖≤2*sqrt 2 := by
      nlinarith only [sq,sq_nonneg (‖a+c‖-‖c-a‖),sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2,
        norm_nonneg (a+c),norm_nonneg (c-a)]
    dsimp only [M]; linarith only [L,R,tot]
  · let v (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x,y]
    let s := sqrt 2/2
    have ss : s^2=1/2 := by dsimp [s]; nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2)]
    have dot x y x' y' : ⟪v x y,v x' y'⟫=x*x'+y*y' := by
      simp [v,PiLp.inner_apply,Fin.sum_univ_two,mul_comm]
    have norm x y (h : x^2+y^2=1) : ‖v x y‖=1 := by
      have t := dot x y x y; rw [real_inner_self_eq_norm_sq] at t; nlinarith [norm_nonneg (v x y)]
    refine ⟨v 1 0,v s s,v 0 1,v (-s) s,norm _ _ (by norm_num),norm _ _ (by linarith),
      norm _ _ (by norm_num),norm _ _ (by nlinarith),?_⟩
    rw [dot,dot,dot,dot]; dsimp only [s,M]; ring

end MathlibExt.Complexity
