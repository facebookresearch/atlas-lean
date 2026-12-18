/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **A sharp odds-spread test guarantees local log-concavity for every binomial mixture.**
For a common panel length $N$, bound all latent odds of a finite mixture between positive $L$ and
$H$. At the middle of three consecutive count bins let $A,B,C$ be the three binomial coefficients.
Every mixture is log-concave there if $4LH B^2\ge AC(L+H)^2$. This threshold is exact: at the two
endpoint odds choose the weights so they contribute equally to the middle bin. Weights in the
formula absorb the zero-success factor; any positive overall rescaling leaves the local test
unchanged.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about bits drawn independently at a
shared uniformly random bias. The uniform log-concavity threshold for mixing binomial panels of
bounded odds is proved here. -/
theorem binomial_mixture_concavity_window {I : Type*} [Fintype I] (N k : ℕ)
    (L H : ℝ) (pL : 0 < L) (lh : L ≤ H) (w r : I → ℝ) (pw : ∀ i, 0 ≤ w i)
    (rng : ∀ i, r i ∈ Set.Icc L H) :
    let A : ℝ := N.choose k; let B : ℝ := N.choose (k+1); let C : ℝ := N.choose (k+2)
    let f := fun j => (N.choose j : ℝ)*(∑ i,w i*r i^j)
    let g := fun j => (N.choose j : ℝ)*(L^j/L^(k+1)+H^j/H^(k+1))
    (A*C*(L+H)^2≤4*L*H*B^2 → f k*f (k+2)≤f (k+1)^2) ∧
      (g k*g (k+2)≤g (k+1)^2 ↔ A*C*(L+H)^2≤4*L*H*B^2) := by
  intro A B C f g; have pH := pL.trans_le lh
  let u := fun i => w i*r i^k; let S := ∑ i,u i
  let T := ∑ i,u i*r i; let V := ∑ i,u i*(r i)^2
  have nn i : 0≤u i := mul_nonneg (pw i) (pow_nonneg (pL.le.trans (rng i).1) _)
  have pos : 0≤S := sum_nonneg fun i _ => nn i
  have one : f k=A*S := rfl
  have two : f (k+1)=B*T := by dsimp [f,T,u,B]; simp_rw [pow_succ (r _) k,mul_assoc]
  have three : f (k+2)=C*V := by dsimp [f,V,u,C]; simp_rw [pow_add (r _) k 2,mul_assoc]
  have sec : V+L*H*S≤(L+H)*T := by
    dsimp only [T,V,S]; rw [mul_sum,mul_sum,←sum_add_distrib]; apply sum_le_sum; intro i _
    have z := mul_nonneg (nn i) (mul_nonneg (sub_nonneg.mpr (rng i).1) (sub_nonneg.mpr (rng i).2))
    linarith only [z]
  have bound : 4*L*H*S*V≤(L+H)^2*T^2 := by
    have z := sq_le_sq₀ (show 0≤V+L*H*S from add_nonneg (sum_nonneg fun i _ =>
      mul_nonneg (nn i) (sq_nonneg _)) (mul_nonneg (mul_nonneg pL.le pH.le) pos))
      (show 0≤(L+H)*T from mul_nonneg (add_nonneg pL.le pH.le) (sum_nonneg fun i _ =>
        mul_nonneg (nn i) (pL.le.trans (rng i).1)))
    nlinarith only [z.mpr sec,sq_nonneg (V-L*H*S)]
  constructor
  · intro h; rw [one,two,three]; have a : 0≤A*C := by dsimp [A,C]; positivity
    have e := mul_le_mul_of_nonneg_left bound a
    have d := mul_le_mul_of_nonneg_right h (sq_nonneg T)
    apply (mul_le_mul_iff_right₀ (show 0<4*L*H by positivity)).mp; nlinarith only [e,d]
  · have zer : g k=A*(1/L+1/H) := by dsimp only [g,A]; rw [pow_succ,pow_succ]; field_simp
    have mid : g (k+1)=2*B := by dsimp only [g,B]; field_simp; ring
    have endp : g (k+2)=C*(L+H) := by
      dsimp only [g,C]; rw [pow_succ L (k+1),pow_succ H (k+1)]; field_simp
    rw [zer,mid,endp]
    constructor
    · intro h; field_simp [pL,pH] at h; nlinarith only [h]
    · intro h; field_simp [pL,pH]; nlinarith only [h]

end MathlibExt.Probability
