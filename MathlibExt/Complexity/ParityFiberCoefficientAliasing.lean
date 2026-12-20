/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Order.SymmDiff
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators symmDiff

/-- **Opposite parity fibers separate the two Walsh coefficients that alias on a hyperplane.**
For real-valued $f$ on the uniform sign cube, write $c(S)=\mathbb E[f\chi_S]$. For every
nonempty $B$, each event $\chi_B=\pm1$ has probability $1/2$, and for every $S$ the expectation
of $f\chi_S$ times the indicator of $\chi_B=\pm1$, divided by the probability of that event, is
$c(S)\pm c(S\mathbin\triangle B)$. Taking half their sum and difference recovers both
coefficients. If a supported $S$ and a missing $U$ are given, the nonempty choice
$B=S\mathbin\triangle U$ leaves $c(S)$ unchanged on both fibers.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.32(a), p. 89, asks for a nonzero hyperplane restriction
preserving a chosen supported coefficient when the spectrum is not full. The two conditional
coefficient formulas, their inverse and the preservation witness are proved here using
normalized ambient parity correlations on the two fibers. -/
theorem parity_fiber_coefficient_aliasing {n : ℕ} (f : BoolCube n → ℝ) :
    let c := boolFourierCoeff n f
    let v := fun (B : Finset (Fin n)) (b : Bool) =>
      𝔼 x,if cubeChi n B x=cubeVal b then (1:ℝ) else 0
    let h := fun (B S : Finset (Fin n)) (b : Bool) =>
      (𝔼 x,if cubeChi n B x=cubeVal b then f x*cubeChi n S x else 0)/v B b
    (∀ B : Finset (Fin n), B.Nonempty → ∀ S,(∀ b,v B b=1/2 ∧ h B S b=c S+cubeVal b*c (S ∆ B)) ∧
      (h B S true+h B S false)/2=c S ∧ (h B S true-h B S false)/2=c (S ∆ B)) ∧
      ∀ S U,c S≠0 → c U=0 → ∃ B : Finset (Fin n),B.Nonempty ∧ ∀ b,h B S b=c S := by
  classical
  intro c v h
  have prod S B x : cubeChi n S x*cubeChi n B x=cubeChi n (S ∆ B) x := by
    have all T : cubeChi n T x=∏ i,if i∈T then cubeVal (x i) else 1 := by simp [cubeChi]
    simp_rw [all]; rw [←prod_mul_distrib]; apply prod_congr rfl; intro i _
    by_cases l : i∈S <;> by_cases r : i∈B <;> simp [mem_symmDiff,l,r]
  have cond B (nb : B.Nonempty) S b : v B b=1/2 ∧ h B S b=c S+cubeVal b*c (S ∆ B) := by
    have bit x : (if cubeChi n B x=cubeVal b then (1:ℝ) else 0)=(1+cubeVal b*cubeChi n B x)/2 := by
      cases b <;> rcases cubeChi_eq_one_or_neg_one B x with e|e <;> norm_num [e]
    have z : (𝔼 x,cubeChi n B x)=0 := by
      rw [expect_eq_sum_div_two_pow,sum_cubeChi_eq_ite]; simp [nb.ne_empty]
    have vb : v B b=1/2 := by
      dsimp only [v]; simp_rw [bit,←expect_div,expect_add_distrib,←mul_expect,z]; simp
    refine ⟨vb,?_⟩; dsimp only [h]; rw [vb]
    have val x : (if cubeChi n B x=cubeVal b then f x*cubeChi n S x else 0)=
        ((f x*cubeChi n S x)+cubeVal b*(f x*cubeChi n (S ∆ B) x))/2 := by
      rw [←prod]; have e := congrArg (fun t => t*(f x*cubeChi n S x)) (bit x)
      simp only [ite_mul,one_mul,zero_mul] at e; rw [e]; ring
    simp_rw [val,←expect_div,expect_add_distrib,←mul_expect,←boolFourierCoeff_eq_expect]
    dsimp [c]; ring
  refine ⟨fun B nb S => ⟨cond B nb S,?_,?_⟩,?_⟩
  · rw [(cond B nb S true).2,(cond B nb S false).2]; simp; ring
  · rw [(cond B nb S true).2,(cond B nb S false).2]; simp
  · intro S U nz z; have ne : S≠U := fun e => nz (e ▸ z)
    refine ⟨S ∆ U,?_,?_⟩
    · by_contra! empty; exact ne (by simpa using empty)
    · intro b; have nb : (S ∆ U).Nonempty := by simpa [nonempty_iff_ne_empty] using ne
      rw [(cond _ nb S b).2,symmDiff_symmDiff_cancel_left,z,mul_zero,add_zero]

end BooleanCube
