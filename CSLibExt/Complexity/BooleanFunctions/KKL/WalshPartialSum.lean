/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.KKL.KKLfromHC

/-!
# Walsh partial sums on the uniform cube

For `f : {0, 1}^ι → ℝ` and a family `K` of subsets of `ι`, the Walsh partial sum
`∑_{S ∈ K} f̂(S) χ_S` keeps the Fourier–Walsh coefficients `f̂(S)` with `S ∈ K`. Its squared
distance to `f`, summed over the cube, is `2^{|ι|}` times the sum of the squares of the discarded
coefficients. The Walsh character is the sign `χ_S(x) = (-1)^{|{i ∈ S : x_i = 1}|}`.

## Main results

* `StatMech.Probability.khc_walshChar_eq_neg_one_pow`: `χ_S(x) = (-1)^{|{i ∈ S : x_i = 1}|}`.
* `StatMech.Probability.khc_sum_sq_sub_walshPartialSum`: the squared distance to a Walsh partial
  sum.

## Implementation notes

The cube, its characters and the coefficients are those of
`CSLibExt.Complexity.BooleanFunctions.KKL.KKLfromHC`: a point of `{0, 1}^ι` is a function
`ι → Bool`, with `true` for `1`, and the distance is computed with `khc_parseval`.
-/

@[expose] public section

open Finset

namespace StatMech
namespace Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- **Walsh characters as signs.** For a finite set `S ⊆ ι` and `x ∈ {0, 1}^ι`, the Walsh character
is `χ_S(x) = (-1)^{|{i ∈ S : x_i = 1}|}`, where `x_i = 1` means `x i = true`.

Source: derived here: the product of the signs over `S` has one factor `-1` for each `i ∈ S` with
`x_i = 1` and the factor `1` otherwise. -/
theorem khc_walshChar_eq_neg_one_pow (S : Finset ι) (x : ι → Bool) :
    khc_walshChar S x = (-1) ^ #{i ∈ S | x i = true} := by
  unfold khc_walshChar khc_sign
  rw [prod_ite, prod_const, prod_const_one, mul_one]

/-- **Squared distance to a Walsh partial sum.** For `f : {0, 1}^ι → ℝ` with Fourier–Walsh
coefficients `f̂(S)` and a family `K` of subsets of `ι`,

`∑_x (f(x) - ∑_{S ∈ K} f̂(S) χ_S(x))² = 2^{|ι|} ∑_{S ∉ K} f̂(S)²`.

Source: derived here: by the orthonormality of the characters, the difference has the coefficient
`0` at `S ∈ K` and `f̂(S)` at `S ∉ K`, and Parseval's identity sums their squares. -/
theorem khc_sum_sq_sub_walshPartialSum (f : (ι → Bool) → ℝ) (K : Finset (Finset ι)) :
    ∑ x, (f x - ∑ S ∈ K, khc_fourierCoeff f S * khc_walshChar S x) ^ 2 =
      2 ^ Fintype.card ι * ∑ S ∈ Kᶜ, khc_fourierCoeff f S ^ 2 := by
  set g : (ι → Bool) → ℝ :=
    fun x => f x - ∑ S ∈ K, khc_fourierCoeff f S * khc_walshChar S x with hg
  -- `g` keeps the coefficients of `f` outside `K` and has none in `K`
  have hcoeff : ∀ T, khc_fourierCoeff g T = if T ∈ K then 0 else khc_fourierCoeff f T := by
    intro T
    have hsum : bnt_uexp (fun x => ∑ S ∈ K,
        khc_fourierCoeff f S * (khc_walshChar S x * khc_walshChar T x)) =
        if T ∈ K then khc_fourierCoeff f T else 0 := by
      rw [khc_uexp_finset_sum]
      simp_rw [khc_uexp_const_mul, khc_orthonormal, mul_ite, mul_one, mul_zero]
      exact sum_ite_eq' K T _
    have hfun : (fun x => g x * khc_walshChar T x) = fun x => f x * khc_walshChar T x -
        ∑ S ∈ K, khc_fourierCoeff f S * (khc_walshChar S x * khc_walshChar T x) := by
      funext x
      simp only [hg, sub_mul, sum_mul, mul_assoc]
    have hsplit : khc_fourierCoeff g T = khc_fourierCoeff f T - bnt_uexp (fun x => ∑ S ∈ K,
        khc_fourierCoeff f S * (khc_walshChar S x * khc_walshChar T x)) := by
      change bnt_uexp (fun x => g x * khc_walshChar T x) =
        bnt_uexp (fun x => f x * khc_walshChar T x) - _
      rw [hfun]
      unfold bnt_uexp
      rw [sum_sub_distrib, sub_div]
    rw [hsplit, hsum]
    split_ifs <;> ring
  have hpow : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpar := khc_parseval g g
  unfold bnt_uexp at hpar
  rw [div_eq_iff hpow] at hpar
  simp_rw [hcoeff] at hpar
  calc ∑ x, g x ^ 2 = ∑ x, g x * g x := by simp_rw [sq]
    _ = 2 ^ Fintype.card ι * ∑ S ∈ Kᶜ, khc_fourierCoeff f S ^ 2 := by
      rw [hpar, mul_comm]
      congr 1
      have hterm : ∀ S, ((if S ∈ K then 0 else khc_fourierCoeff f S) *
          if S ∈ K then 0 else khc_fourierCoeff f S) =
          if S ∈ Kᶜ then khc_fourierCoeff f S ^ 2 else 0 := by
        intro S
        by_cases hS : S ∈ K <;> simp [hS, sq]
      simp_rw [hterm]
      rw [sum_ite_mem, univ_inter]

end Probability
end StatMech
