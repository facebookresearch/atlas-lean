/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Finset
open scoped BigOperators

/-- **One extra tie ratio at doubled resolution identifies anonymous geometric clocks.**
There are $n+3$ independent clocks for any natural $n$. Each clock rings independently at each
tick with a fixed probability strictly between zero and one. Only the multiplicity of the first
nonempty tick is recorded, without names or waiting times. Write $u_i>0$ for the failure odds
of clock $i$. Divide each nonempty multiplicity frequency by the full-tie frequency; the ratio
for size $j$ is the degree-$j$ coefficient of the displayed product. In a second experiment,
group consecutive ticks in pairs and count each clock at most once per group. It suffices to
add just the near-full to full ratio in this second experiment: all the individual odds are
then determined up to permutation, including repetitions. The calibration below subtracts
half the single-tick near-full ratio, which is already among the first readings.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, defines independent finite coordinates. The
doubled-resolution tie experiment and rate reconstruction are derived here. -/
theorem coarsened_first_tie_multiplicity (n : ℕ) (p q : Fin (n + 3) → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    let P := fun (u : Fin (n+3) → ℝ) => ∏ i,(X+C (u i))
    let extra := fun (u : Fin (n+3) → ℝ) => ∑ i,((u i)^2/(1+2*u i)-u i/2)
    (∀ j : ℕ,0<j → (P p).coeff j=(P q).coeff j) → extra p=extra q →
      univ.val.map p=univ.val.map q := by
  classical
  intro P extra eq ex
  let m : ℝ := (P p).coeff 0-(P q).coeff 0
  have diff : P p=P q+C m := by
    ext j; cases j with
    | zero => simp [m]
    | succ j => simpa [coeff_C] using eq (j+1) (Nat.succ_pos _)
  have der : derivative (P p)=derivative (P q) := by rw [diff,derivative_add,derivative_C,add_zero]
  let atHalf := fun u => (P u).eval (1/2)
  let S := fun (u : Fin (n+3) → ℝ) => ∑ i,1/((1/2:ℝ)+u i)
  have logder (u : Fin (n+3) → ℝ) (h : ∀ i,0<u i) :
      (derivative (P u)).eval (1/2)=S u*atHalf u := by
    dsimp only [S,atHalf,P]; rw [derivative_prod_finset,eval_finsetSum,sum_mul,eval_prod]
    apply sum_congr rfl; intro j _
    simp only [derivative_add,derivative_X,derivative_C,add_zero,mul_one,
      eval_prod,eval_add,eval_X,eval_C]
    rw [←prod_erase_mul univ (fun i => (1/2:ℝ)+u i) (mem_univ j)]
    have hj : (1/2:ℝ)+u j≠0 := by linarith only [h j]
    rw [mul_left_comm,div_mul_cancel₀ _ hj,mul_one]
  have convertExtra (u : Fin (n+3) → ℝ) (h : ∀ i,0<u i) :
      8*extra u=S u-∑ _ : Fin (n+3),(2:ℝ) := by
    dsimp only [extra,S]; rw [mul_sum,←sum_sub_distrib]; apply sum_congr rfl; intro j _
    have nz : 1+2*u j≠0 := by linarith only [h j]
    have reciprocal : 1/((1/2:ℝ)+u j)=2/(1+2*u j) := by
      apply (div_eq_div_iff (by linarith only [h j]) nz).mpr; ring
    rw [reciprocal]; have cancel := div_mul_cancel₀ ((u j)^2) nz
    have cancel' := div_mul_cancel₀ (2:ℝ) nz
    apply mul_right_cancel₀ nz; linear_combination 8*cancel-cancel'
  have ss : S p=S q := by linarith only [convertExtra p hp,convertExtra q hq,ex]
  have spos : 0<S q := sum_pos (fun i _ => one_div_pos.mpr (by linarith only [hq i])) univ_nonempty
  have ev := congrArg (eval (1/2 : ℝ)) der
  rw [logder p hp,logder q hq,ss] at ev
  have val := mul_left_cancel₀ spos.ne' ev
  change (P p).eval (1/2)=(P q).eval (1/2) at val; rw [diff,eval_add,eval_C] at val
  have ident : P p=P q := by rw [diff,show m=0 by linarith only [val],map_zero,add_zero]
  have roots (u : Fin (n+3) → ℝ) : (P u).roots=(univ.val.map u).map Neg.neg := by
    rw [←roots_multiset_prod_X_sub_C ((univ.val.map u).map Neg.neg)]
    congr 1; dsimp only [P]; rw [prod_eq_multiset_prod,Multiset.map_map,Multiset.map_map]
    simp [Function.comp_def,sub_eq_add_neg]
  apply Multiset.map_injective (f := Neg.neg) neg_injective
  rw [←roots,←roots,ident]

end MathlibExt.Probability
