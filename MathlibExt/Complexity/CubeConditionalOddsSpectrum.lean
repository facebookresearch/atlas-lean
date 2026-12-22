/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **The log spectrum detects unit odds on every forbidden pair of cube directions.**
Let `p` be a strictly positive weight on the Boolean cube, `c` the Walsh coefficients of
`log p`, and `R` any relation on coordinates; its pairs `(i, j)` are the forbidden ordered pairs,
which may include pairs `(i, i)`. The odds of `(i, j)` at `x` are `p x` times `p` at `x` flipped
in `i` and then `j`, divided by the product of `p` at `x` flipped in `i` and at `x` flipped in
`j`; for distinct coordinates this is the cross-product ratio of the square through `x` in
directions `i, j`, and for `i = j` it is `p x ^ 2` divided by the square of `p` at `x` flipped
in `i`. A label `S` is allowed when no ordered pair of its elements (equal ones included) lies
in `R`. Then:
* for all coordinates `i, j`, the uniform average over the whole cube of the squared logarithm
  of the odds of `(i, j)` equals sixteen times the sum of `c S ^ 2` over the labels `S`
  containing both `i` and `j`;
* the odds of every forbidden pair equal one at every point exactly when `c S = 0` for every
  label `S` that is not allowed;
* in that case `p x` is the product, over the allowed labels `S`, of `exp (c S * cubeChi n S x)`.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.26, p. 49, gives the Walsh expansion of a coordinate
half-difference. Applying two such differences to the logarithm of a strictly positive cube
weight, the square-odds energy identity, the clique support criterion for forbidden pairs and
the resulting positive factorization are proved here, not stated by the proposition. -/
theorem cube_conditional_odds_spectrum {n : ℕ} (p : BoolCube n → ℝ) (hp : ∀ x, 0 < p x)
    (R : Fin n → Fin n → Prop) [DecidableRel R] :
    let l := fun x => log (p x)
    let c := boolFourierCoeff n l
    let odds := fun i j x =>
      p x*p (flipCoord (flipCoord x i) j)/(p (flipCoord x i)*p (flipCoord x j))
    let ok := fun S : Finset (Fin n) => ∀ i∈S,∀ j∈S,¬R i j
    (∀ i j,(𝔼 x,(log (odds i j x))^2)=16*∑ S with i∈S ∧ j∈S,c S^2) ∧
      ((∀ i j,R i j → ∀ x,odds i j x=1) ↔ ∀ S,¬ok S → c S=0) ∧
      ((∀ S,¬ok S → c S=0) → ∀ x,p x=∏ S with ok S,exp (c S*cubeChi n S x)) := by
  classical
  intro l c odds ok
  let d := fun (g : BoolCube n → ℝ) i x => g x-g (flipCoord x i)
  have co g i S : boolFourierCoeff n (d g i) S=if i∈S then 2*boolFourierCoeff n g S else 0 := by
    dsimp only [d]; rw [boolFourierCoeff_sub,boolFourierCoeff_comp_flipCoord]; split_ifs <;> ring
  have lo i j x : log (odds i j x)=d (d l j) i x := by
    dsimp only [odds,d,l]
    rw [log_div (mul_pos (hp _) (hp _)).ne' (mul_pos (hp _) (hp _)).ne',
      log_mul (hp _).ne' (hp _).ne',
      log_mul (hp _).ne' (hp _).ne']; ring
  have energy i j : (𝔼 x,(log (odds i j x))^2)=16*∑ S with i∈S ∧ j∈S,c S^2 := by
    simp_rw [lo,expect_sq_eq_sum_boolFourierCoeff_sq,co]; rw [mul_sum,sum_filter]
    apply sum_congr rfl; intro S _
    by_cases a : i∈S <;> by_cases b : j∈S <;> simp [a,b,c]; ring
  have localEq i j : (∀ x,odds i j x=1) ↔ ∀ S,i∈S → j∈S → c S=0 := by
    constructor
    · intro eq S hi hj; have e := energy i j; simp only [eq,log_one,Fintype.expect_const] at e
      have z : (∑ S : Finset (Fin n) with i∈S ∧ j∈S,c S^2)=0 := by linarith only [e]
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp z S
        (by simp [hi,hj]))
    · intro vanish x; have e := energy i j
      have z : (∑ S : Finset (Fin n) with i∈S ∧ j∈S,c S^2)=0 := sum_eq_zero (fun S hs => by
        rw [vanish S (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2]; norm_num)
      rw [z,mul_zero] at e
      have sq := (expect_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp e x (mem_univ _)
      have eq := sq_eq_zero_iff.mp sq
      have pos : 0<odds i j x := div_pos (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _))
      exact log_injOn_pos pos one_pos (eq.trans log_one.symm)
  refine ⟨energy,?_,?_⟩
  · simp_rw [localEq]; dsimp only [ok]; constructor <;> grind
  · intro vanish x; rw [←exp_sum]; have e := sum_boolFourierCoeff_mul_cubeChi l x
    have z : (∑ S with ok S,c S*cubeChi n S x)=∑ S,c S*cubeChi n S x :=
      sum_subset (filter_subset ..) (fun S _ h => by simp [vanish S (by simpa using h)])
    rw [z]; change _=exp (∑ S,boolFourierCoeff n l S*cubeChi n S x); rw [e]
    exact (exp_log (hp x)).symm

end BooleanCube
