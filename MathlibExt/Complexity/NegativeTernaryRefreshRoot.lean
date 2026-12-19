/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Two identical ternary stochastic steps cannot realize retention below minus one third.**
The ternary refresh kernel has diagonal $(1+2r)/3$ and off-diagonal $(1-r)/3$.
For negative $r$ it is the square of a nonnegative row-stochastic matrix, without a
reversibility or symmetry assumption on the factor, exactly when $r\ge-1/3$.
Thus some perfectly valid negative refresh steps cannot be split into two equal steps.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.12(b), p. 236, asks for the allowable negative refresh
parameters on a uniform alphabet. The sharper boundary for implementation by two identical
stochastic steps on three letters is proved here. -/
theorem negative_ternary_refresh_root (r : ℝ) (neg : r < 0) :
    let K := fun i j : Fin 3 => (1-r)/3+if i=j then r else 0
    (∃ Q : Fin 3 → Fin 3 → ℝ, (∀ i j,0≤Q i j) ∧ (∀ i,(∑ j,Q i j)=1) ∧
      ∀ i j,(∑ k,Q i k*Q k j)=K i j) ↔ -(1/3:ℝ)≤r := by
  intro K; constructor
  · rintro ⟨Q,nn,rows,sq⟩
    let A := Q 0 0-Q 2 0; let B := Q 0 1-Q 2 1
    let C := Q 1 0-Q 2 0; let D := Q 1 1-Q 2 1
    have last i : Q i 2=1-Q i 0-Q i 1 := by
      have h := rows i; simp [Fin.sum_univ_succ] at h; linarith
    have entry i j := sq i j
    have diag00 := entry 0 0; have diag11 := entry 1 1; have diag22 := entry 2 2
    have low0 := entry 2 0; have low1 := entry 2 1; have off := entry 0 1
    norm_num [K,Fin.sum_univ_succ] at diag00 diag11 diag22 low0 low1 off
    have d : A^2+B*C=r := by
      dsimp only [A,B,C]; nlinarith only [diag00,low0,congrArg (·*Q 2 0) (last 0),
        congrArg (·*Q 2 0) (last 2)]
    have e : B*(A+D)=0 := by
      dsimp only [A,B,D]; nlinarith only [off,low1,congrArg (·*Q 2 1) (last 0),
        congrArg (·*Q 2 1) (last 2)]
    have nz : B≠0 := by intro z; rw [z,zero_mul,add_zero] at d; linarith only [d,neg,sq_nonneg A]
    have tr := (mul_eq_zero.mp e).resolve_left nz; dsimp only [A,D] at tr
    have trace : Q 0 0+Q 1 1+Q 2 2=1 := by linarith only [tr,last 2]
    have tr2 : 1≤3*((Q 0 0)^2+(Q 1 1)^2+(Q 2 2)^2) := by
      nlinarith only [congrArg (fun z : ℝ => z^2) trace,sq_nonneg (Q 0 0-Q 1 1),
        sq_nonneg (Q 1 1-Q 2 2),sq_nonneg (Q 2 2-Q 0 0)]
    linarith only [diag00,diag11,diag22,tr2,mul_nonneg (nn 0 1) (nn 1 0),
      mul_nonneg (nn 0 2) (nn 2 0),mul_nonneg (nn 1 2) (nn 2 1)]
  · intro lower; let t := Real.sqrt (-r/3); have pt : 0≤t := Real.sqrt_nonneg _
    have st : t^2= -r/3 := Real.sq_sqrt (by linarith only [neg])
    have upper : t≤1/3 := by
      apply (sq_le_sq₀ pt (by norm_num : 0≤(1/3:ℝ))).mp; linarith only [st,lower]
    let a : ℝ := 1/3
    let Q : Fin 3 → Fin 3 → ℝ := ![![a,a+t,a-t],![a-t,a,a+t],![a+t,a-t,a]]
    refine ⟨Q,?_,?_,?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [Q,a] <;> linarith only [pt,upper]
    · intro i; fin_cases i <;> norm_num [Q,a,Fin.sum_univ_succ] <;> ring
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [Q,K,a,Fin.sum_univ_succ] <;>
        nlinarith only [st]

end MathlibExt.Probability
