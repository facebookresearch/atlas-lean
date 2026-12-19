/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoLocusCoalescent
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.LinearCombination

/-!
# Two-locus Wright–Fisher diffusion with selection and an explicit diffusion coefficient

Two loci `A` and `B`, with alleles `A₁, A₂` and `B₁, B₂`, in a diploid, randomly mating
population of `N` individuals, at recombination fraction `r`. Viability selection is
multiplicative across loci; at `A` the genotypes `A₁A₁`, `A₁A₂`, `A₂A₂` have relative viabilities
`1`, `1 - h_A s_A`, `1 - s_A`, and likewise at `B`. With time in units of `2 N` generations and
`α_A = 2 N s_A`, `α_B = 2 N s_B`, `ρ = 4 N r`, He, Dai, Beaumont and Yu (2020, Materials and
Methods, *Wright–Fisher diffusion*) write the frequencies `X = (X₁, X₂, X₃, X₄)` of the haplotypes
`1 = A₁B₁`, `2 = A₁B₂`, `3 = A₂B₁`, `4 = A₂B₂` as a solution of `dX = μ(X) dt + σ(X) dW`, with
`W` a six-dimensional standard Brownian motion and an explicit `4 × 6` diffusion coefficient `σ`
that has one column per pair of haplotypes (their Eqs. 2, 4 and 5).

Haplotypes are gametes `g : Bool × Bool` in the encoding of
`Domains.Biology.PopulationGenetics.Linkage` (`true` for `A₁` at the first locus and for `B₁` at
the second), so the haplotypes `1, 2, 3, 4` are `(true, true)`, `(true, false)`, `(false, true)`,
`(false, false)`, and `p_A = x₁ + x₂` is `alleleFreqFst x true`, `p_B = x₁ + x₃` is
`alleleFreqSnd x true` and `D = x₁ x₄ - x₂ x₃` is `linkageDiseq x`. The drift is written with
`1 - p_A` and `1 - p_B`, as the page does; the source writes `x₃ + x₄` and `x₂ + x₄`, which agree
with them on the simplex.

The Wright–Fisher infinitesimal covariance is `Σ(x) = diagonal x - vecMulVec x x`, with
`Σ_{gg} = x_g (1 - x_g)` and `Σ_{gh} = -x_g x_h` for `g ≠ h`. The generator of
`dX = μ dt + s dW`, for a `4 × κ` matrix `s` and a `κ`-dimensional `W`, is the second-order
operator `f ↦ ∑_g μ_g ∂_g f + ½ ∑_{g,h} (s sᵀ)_{gh} ∂_g ∂_h f`; it is taken here on polynomials
`f` in the four frequencies, as `twoLocusGenerator` is.

## Main definitions

* `HaplotypePair`: the six pairs `{1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}` of distinct
  haplotypes, indexing the columns of `σ`.
* `selectionDrift`, `drift`: the drift `μ` and its selection part.
* `diffusionCoeff`: the diffusion coefficient `σ`.

## Main result

* `diffusionCoeff_mul_transpose_and_generator`: on the simplex, `σ σᵀ = Σ`; `Σ` has a `4 × 3`
  square root; for every square root `s` of `Σ` (`σ` itself and every `4 × 3` one) the generator
  of `dX = μ dt + s dW` is the neutral two-locus generator `twoLocusGenerator ρ 0` plus the
  selection drift; the entries of `σ` are continuous functions of `x` (on all of `ℝ⁴`); and the
  drift and every column of `σ` sum to `0`, so every increment `μ(x) dt + σ(x) dW` keeps the
  frequencies summing to `1`.

## References

* Z. He, X. Dai, M. Beaumont and F. Yu, *Detecting and quantifying natural selection at two
  linked loci from time series data of allele frequencies with forward-in-time simulations*,
  Genetics 216 (2020), 521–541, Materials and Methods, *Wright–Fisher diffusion*, Eqs. 1–5.
-/

@[expose] public section

open MvPolynomial Matrix
open MathlibExt.Biology.PopulationGenetics.Linkage
open MathlibExt.Biology.PopulationGenetics.TwoLocusCoalescent

namespace Domains.Biology.PopulationGenetics.Diffusion.TwoLocusSelection

/-- The six unordered pairs `{i, j}` of distinct haplotypes, in the column order of the diffusion
coefficient of He, Dai, Beaumont and Yu (2020, Eq. 5), with the haplotypes numbered `1 = A₁B₁`,
`2 = A₁B₂`, `3 = A₂B₁`, `4 = A₂B₂`. -/
inductive HaplotypePair
  /-- The pair `{1, 2}`. -/
  | p12
  /-- The pair `{1, 3}`. -/
  | p13
  /-- The pair `{1, 4}`. -/
  | p14
  /-- The pair `{2, 3}`. -/
  | p23
  /-- The pair `{2, 4}`. -/
  | p24
  /-- The pair `{3, 4}`. -/
  | p34
  deriving DecidableEq

namespace HaplotypePair

instance : Fintype HaplotypePair :=
  ⟨{p12, p13, p14, p23, p24, p34}, by intro i; cases i <;> simp⟩

-- A sum over the six pairs.
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : HaplotypePair → M) :
    ∑ k, f k = f p12 + f p13 + f p14 + f p23 + f p24 + f p34 := by
  change ∑ k ∈ {p12, p13, p14, p23, p24, p34}, f k = _
  simp [Finset.sum_insert, add_assoc]

/-- The haplotype of a pair with the smaller number, as a gamete: `1 = A₁B₁` is `(true, true)`,
`2 = A₁B₂` is `(true, false)` and `3 = A₂B₁` is `(false, true)`. -/
def fst : HaplotypePair → Bool × Bool
  | p12 | p13 | p14 => (true, true)
  | p23 | p24 => (true, false)
  | p34 => (false, true)

/-- The haplotype of a pair with the larger number, as a gamete: `2 = A₁B₂` is `(true, false)`,
`3 = A₂B₁` is `(false, true)` and `4 = A₂B₂` is `(false, false)`. -/
def snd : HaplotypePair → Bool × Bool
  | p12 => (true, false)
  | p13 | p23 => (false, true)
  | p14 | p24 | p34 => (false, false)

end HaplotypePair

open HaplotypePair

/-- The selection part of the drift of the two-locus Wright–Fisher diffusion with selection
(He, Dai, Beaumont and Yu 2020, Eq. 2), for scaled selection coefficients `αA = 2 N s_A`,
`αB = 2 N s_B` and dominance parameters `hA`, `hB`: at haplotype `g` it is
`αA x_g (1 - p_A) η_A` if `g` carries `A₁` and `-αA x_g p_A η_A` if it carries `A₂`, plus
`αB x_g (1 - p_B) η_B` if `g` carries `B₁` and `-αB x_g p_B η_B` if it carries `B₂`, where
`p_A = x₁ + x₂`, `p_B = x₁ + x₃`, `η_A = p_A h_A + (1 - p_A)(1 - h_A)` and
`η_B = p_B h_B + (1 - p_B)(1 - h_B)`. It is a polynomial in `x`, defined for all real `x` and all
real parameters. -/
def selectionDrift (αA αB hA hB : ℝ) (x : Bool × Bool → ℝ) (g : Bool × Bool) : ℝ :=
  αA * x g * (if g.1 then 1 - alleleFreqFst x true else -alleleFreqFst x true) *
      (alleleFreqFst x true * hA + (1 - alleleFreqFst x true) * (1 - hA)) +
    αB * x g * (if g.2 then 1 - alleleFreqSnd x true else -alleleFreqSnd x true) *
      (alleleFreqSnd x true * hB + (1 - alleleFreqSnd x true) * (1 - hB))

/-- The drift `μ(x)` of the two-locus Wright–Fisher diffusion with selection (He, Dai, Beaumont
and Yu 2020, Eq. 2), with `ρ = 4 N r`: the selection drift minus `(ρ / 2) D` at the coupling
haplotypes `1 = A₁B₁`, `4 = A₂B₂` and plus `(ρ / 2) D` at `2 = A₁B₂`, `3 = A₂B₁`, where
`D = x₁ x₄ - x₂ x₃`. Written out, with the notation of `selectionDrift`,

* `μ₁ = αA x₁ (1 - p_A) η_A + αB x₁ (1 - p_B) η_B - (ρ / 2) D`,
* `μ₂ = αA x₂ (1 - p_A) η_A - αB x₂ p_B η_B + (ρ / 2) D`,
* `μ₃ = -αA x₃ p_A η_A + αB x₃ (1 - p_B) η_B + (ρ / 2) D`,
* `μ₄ = -αA x₄ p_A η_A - αB x₄ p_B η_B - (ρ / 2) D`.

It is a polynomial in `x`, defined for all real `x` and all real parameters. -/
noncomputable def drift (αA αB hA hB ρ : ℝ) (x : Bool × Bool → ℝ) (g : Bool × Bool) : ℝ :=
  selectionDrift αA αB hA hB x g - ρ / 2 * (if g.1 = g.2 then 1 else -1) * linkageDiseq x

/-- The `4 × 6` diffusion coefficient `σ(x)` of the two-locus Wright–Fisher diffusion (He, Dai,
Beaumont and Yu 2020, Eq. 5): the column of the pair `{i, j}`, with `i` the haplotype with the
smaller number, has `√(x_i x_j)` in row `i`, `-√(x_i x_j)` in row `j` and `0` in the other two
rows. `Real.sqrt` is `0` at negative arguments, so for `x` outside the nonnegative orthant an
entry whose product `x_i x_j` is negative is `0`. -/
noncomputable def diffusionCoeff (x : Bool × Bool → ℝ) : Matrix (Bool × Bool) HaplotypePair ℝ :=
  of fun g k => (if g = k.fst then 1 else if g = k.snd then -1 else 0) *
    Real.sqrt (x k.fst * x k.snd)

-- On the simplex, `σ σᵀ` is the Wright–Fisher covariance `diagonal x - vecMulVec x x`.
theorem diffusionCoeff_mul_transpose {x : Bool × Bool → ℝ} (hx0 : ∀ g, 0 ≤ x g)
    (hx : ∑ g, x g = 1) :
    diffusionCoeff x * (diffusionCoeff x)ᵀ = diagonal x - vecMulVec x x := by
  have hs : ∀ k : HaplotypePair,
      Real.sqrt (x k.fst * x k.snd) * Real.sqrt (x k.fst * x k.snd) = x k.fst * x k.snd :=
    fun k => Real.mul_self_sqrt (mul_nonneg (hx0 _) (hx0 _))
  rw [sum_four] at hx
  ext g h
  have hgh : (diffusionCoeff x * (diffusionCoeff x)ᵀ) g h =
      ∑ k : HaplotypePair, (if g = k.fst then 1 else if g = k.snd then -1 else 0) *
        (if h = k.fst then 1 else if h = k.snd then -1 else 0) * (x k.fst * x k.snd) := by
    simp only [Matrix.mul_apply, transpose_apply, diffusionCoeff, of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hs k
    generalize Real.sqrt (x k.fst * x k.snd) = s at hk ⊢
    rw [← hk]
    ring
  rw [hgh, HaplotypePair.sum_univ]
  simp only [Matrix.sub_apply, diagonal_apply, vecMulVec_apply]
  rcases g with ⟨_ | _, _ | _⟩ <;> rcases h with ⟨_ | _, _ | _⟩ <;>
    simp only [HaplotypePair.fst, HaplotypePair.snd, Prod.mk.injEq, Bool.false_eq_true,
      Bool.true_eq_false, and_false, and_self, and_true, ↓reduceIte, mul_one, mul_zero, mul_neg,
      neg_mul, one_mul, zero_mul, neg_neg, add_zero, zero_add, zero_sub] <;>
    first
    | ring1
    | linear_combination x (true, true) * hx
    | linear_combination x (true, false) * hx
    | linear_combination x (false, true) * hx
    | linear_combination x (false, false) * hx

open scoped MatrixOrder in
-- On the simplex, the Wright–Fisher covariance has a `4 × 3` square root.
theorem exists_fin_three_mul_transpose_eq {x : Bool × Bool → ℝ} (hx0 : ∀ g, 0 ≤ x g)
    (hx : ∑ g, x g = 1) :
    ∃ ν : Matrix (Bool × Bool) (Fin 3) ℝ, ν * νᵀ = diagonal x - vecMulVec x x := by
  set S := diagonal x - vecMulVec x x with hSdef
  have hS : S.PosSemidef := by
    rw [hSdef, ← diffusionCoeff_mul_transpose hx0 hx, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose _
  -- `U` has orthonormal columns spanning the vectors whose entries sum to `0`.
  set U : Matrix (Bool × Bool) (Fin 3) ℝ := of fun g i =>
    ![if g.1 then 1 / 2 else -1 / 2, if g.2 then 1 / 2 else -1 / 2,
      if g.1 = g.2 then 1 / 2 else -1 / 2] i with hUdef
  set J : Matrix (Bool × Bool) (Bool × Bool) ℝ := of fun _ _ => 1 with hJdef
  have hUU : U * Uᵀ = 1 - (1 / 4 : ℝ) • J := by
    ext g h
    simp only [hUdef, hJdef, Matrix.mul_apply, transpose_apply, of_apply, Fin.sum_univ_three,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rcases g with ⟨_ | _, _ | _⟩ <;> rcases h with ⟨_ | _, _ | _⟩ <;> norm_num
  rw [sum_four] at hx
  have hSJ : S * J = 0 := by
    ext g h
    simp only [hSdef, hJdef, Matrix.mul_apply, of_apply, mul_one, Matrix.sub_apply,
      diagonal_apply, vecMulVec_apply, Matrix.zero_apply, sum_four]
    rcases g with ⟨_ | _, _ | _⟩ <;>
      simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, and_self,
        and_true, ↓reduceIte, zero_sub] <;>
      first
      | linear_combination (-x (true, true)) * hx
      | linear_combination (-x (true, false)) * hx
      | linear_combination (-x (false, true)) * hx
      | linear_combination (-x (false, false)) * hx
  have hJS : J * S = 0 := by
    ext g h
    simp only [hSdef, hJdef, Matrix.mul_apply, of_apply, one_mul, Matrix.sub_apply,
      diagonal_apply, vecMulVec_apply, Matrix.zero_apply, sum_four]
    rcases h with ⟨_ | _, _ | _⟩ <;>
      simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, and_self,
        and_true, ↓reduceIte, zero_sub] <;>
      first
      | linear_combination (-x (true, true)) * hx
      | linear_combination (-x (true, false)) * hx
      | linear_combination (-x (false, true)) * hx
      | linear_combination (-x (false, false)) * hx
  have hM : (Uᵀ * S * U).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same U
  set R := CFC.sqrt (Uᵀ * S * U) with hRdef
  have hR : R * R = Uᵀ * S * U := CFC.sqrt_mul_sqrt_self _ hM.nonneg
  have hRt : Rᵀ = R := by
    have h := (CFC.sqrt_nonneg (Uᵀ * S * U)).posSemidef.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  refine ⟨U * R, ?_⟩
  calc U * R * (U * R)ᵀ = U * (R * R) * Uᵀ := by
        rw [transpose_mul, hRt]; simp only [Matrix.mul_assoc]
    _ = U * Uᵀ * S * (U * Uᵀ) := by rw [hR]; simp only [Matrix.mul_assoc]
    _ = S := by
        rw [hUU, sub_mul, one_mul, smul_mul_assoc, hJS, smul_zero, sub_zero, mul_sub, mul_one,
          mul_smul_comm, hSJ, smul_zero, sub_zero]

-- With diffusion matrix `Σ(x)`, the generator is the neutral two-locus generator without
-- mutation plus the selection drift (at every `x`).
theorem generator_eq_twoLocusGenerator (αA αB hA hB ρ : ℝ) (x : Bool × Bool → ℝ)
    (f : MvPolynomial (Bool × Bool) ℝ) :
    ∑ g, drift αA αB hA hB ρ x g * eval x (pderiv g f) +
        1 / 2 * ∑ g, ∑ h, (diagonal x - vecMulVec x x) g h * eval x (pderiv g (pderiv h f)) =
      eval x (twoLocusGenerator ρ 0 f) +
        ∑ g, selectionDrift αA αB hA hB x g * eval x (pderiv g f) := by
  simp only [twoLocusGenerator, drift, diseqPoly, map_add, map_mul, map_sub, eval_C,
    eval_X, Matrix.sub_apply, diagonal_apply, vecMulVec_apply, linkageDiseq, apply_ite (eval x),
    map_one, map_zero, zero_mul, add_zero, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_self, and_false,
    false_and, ite_true, ite_false]
  ring

-- The drift sums to `0` on the hyperplane `∑ g, x g = 1`.
theorem sum_drift (αA αB hA hB ρ : ℝ) {x : Bool × Bool → ℝ} (hx : ∑ g, x g = 1) :
    ∑ g, drift αA αB hA hB ρ x g = 0 := by
  rw [sum_four] at hx
  simp only [drift, selectionDrift, linkageDiseq, alleleFreqFst, alleleFreqSnd,
    Fintype.sum_prod_type, Fintype.sum_bool, ite_true]
  simp only [Bool.true_eq_false, Bool.false_eq_true, ite_false]
  linear_combination
    (-(αA * (x (true, true) + x (true, false)) *
        ((x (true, true) + x (true, false)) * hA +
          (1 - (x (true, true) + x (true, false))) * (1 - hA)) +
      αB * (x (true, true) + x (false, true)) *
        ((x (true, true) + x (false, true)) * hB +
          (1 - (x (true, true) + x (false, true))) * (1 - hB)))) * hx

-- Every column of `σ(x)` sums to `0` (at every `x`).
theorem sum_diffusionCoeff (x : Bool × Bool → ℝ) (k : HaplotypePair) :
    ∑ g, diffusionCoeff x g k = 0 := by
  cases k <;> simp [diffusionCoeff, HaplotypePair.fst, HaplotypePair.snd, sum_four]

-- The entries of `σ(x)` are continuous functions of `x ∈ ℝ⁴`.
theorem continuous_diffusionCoeff (g : Bool × Bool) (k : HaplotypePair) :
    Continuous fun x : Bool × Bool → ℝ => diffusionCoeff x g k := by
  simp only [diffusionCoeff, of_apply]
  fun_prop

-- Every increment `μ(x) dt + σ(x) dW` keeps the frequencies summing to `1`.
theorem sum_add_drift_add_mulVec (αA αB hA hB ρ : ℝ) {x : Bool × Bool → ℝ} (hx : ∑ g, x g = 1)
    (dt : ℝ) (dW : HaplotypePair → ℝ) :
    ∑ g, (x g + drift αA αB hA hB ρ x g * dt + (diffusionCoeff x *ᵥ dW) g) = 1 := by
  have hW : ∑ g, (diffusionCoeff x *ᵥ dW) g = 0 := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, sum_diffusionCoeff]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hx,
    sum_drift αA αB hA hB ρ hx, hW]
  ring

/-- **Two-locus Wright–Fisher diffusion with selection and an explicit diffusion coefficient**
(He, Dai, Beaumont and Yu 2020, Materials and Methods, *Wright–Fisher diffusion*, Eqs. 1–5). Let
`x` be haplotype frequencies on the simplex (`0 ≤ x g` for every `g` and `∑ g, x g = 1`), let
`αA`, `αB`, `hA`, `hB` and `ρ` be any real numbers, and let `Σ(x) = diagonal x - vecMulVec x x`,
the Wright–Fisher infinitesimal covariance, with `Σ_{gg} = x_g (1 - x_g)` and `Σ_{gh} = -x_g x_h`
for `g ≠ h`. Then:

1. `σ(x) σ(x)ᵀ = Σ(x)`, for the diffusion coefficient `σ = diffusionCoeff`;
2. `Σ(x)` has a `4 × 3` square root `ν`, `ν νᵀ = Σ(x)`;
3. for every `4 × κ` matrix `s` with `s sᵀ = Σ(x)`, in particular `s = σ(x)` (by 1) and every
   `4 × 3` square root of `Σ(x)`, the generator of `dX = μ dt + s dW` applied to a polynomial `f`
   in the four frequencies, `∑_g μ_g ∂_g f + ½ ∑_{g,h} (s sᵀ)_{gh} ∂_g ∂_h f` at `x` with
   `μ = drift αA αB hA hB ρ`, is the neutral two-locus generator without mutation,
   `twoLocusGenerator ρ 0 f`, plus `∑_g selectionDrift αA αB hA hB x g ∂_g f`, both at `x`. So it
   is the same for all such `s`, namely `∑_g μ_g ∂_g f + ½ ∑_{g,h} Σ_{gh} ∂_g ∂_h f`;
4. every entry of `σ` is a continuous function on all of `ℝ⁴`, the boundary of the simplex
   included;
5. the drift sums to `0`, `∑_g μ_g(x) = 0`, and every column of `σ(x)` sums to `0`, so for every
   real `dt` and every `dW ∈ ℝ⁶` the increment `μ(x) dt + σ(x) dW` sums to `0` and
   `x + μ(x) dt + σ(x) dW` again sums to `1`. -/
theorem diffusionCoeff_mul_transpose_and_generator (αA αB hA hB ρ : ℝ) {x : Bool × Bool → ℝ}
    (hx0 : ∀ g, 0 ≤ x g) (hx : ∑ g, x g = 1) :
    diffusionCoeff x * (diffusionCoeff x)ᵀ = diagonal x - vecMulVec x x ∧
      (∃ ν : Matrix (Bool × Bool) (Fin 3) ℝ, ν * νᵀ = diagonal x - vecMulVec x x) ∧
      (∀ (κ : Type) [Fintype κ] (s : Matrix (Bool × Bool) κ ℝ),
        s * sᵀ = diagonal x - vecMulVec x x → ∀ f : MvPolynomial (Bool × Bool) ℝ,
          ∑ g, drift αA αB hA hB ρ x g * eval x (pderiv g f) +
              1 / 2 * ∑ g, ∑ h, (s * sᵀ) g h * eval x (pderiv g (pderiv h f)) =
            eval x (twoLocusGenerator ρ 0 f) +
              ∑ g, selectionDrift αA αB hA hB x g * eval x (pderiv g f)) ∧
      (∀ g k, Continuous fun y : Bool × Bool → ℝ => diffusionCoeff y g k) ∧
      ∑ g, drift αA αB hA hB ρ x g = 0 ∧ (∀ k, ∑ g, diffusionCoeff x g k = 0) ∧
      ∀ (dt : ℝ) (dW : HaplotypePair → ℝ),
        ∑ g, (x g + drift αA αB hA hB ρ x g * dt + (diffusionCoeff x *ᵥ dW) g) = 1 :=
  ⟨diffusionCoeff_mul_transpose hx0 hx, exists_fin_three_mul_transpose_eq hx0 hx,
    fun _ _ _ hs f => hs ▸ generator_eq_twoLocusGenerator αA αB hA hB ρ x f,
    continuous_diffusionCoeff, sum_drift αA αB hA hB ρ hx, sum_diffusionCoeff x,
    sum_add_drift_add_mulVec αA αB hA hB ρ hx⟩

end Domains.Biology.PopulationGenetics.Diffusion.TwoLocusSelection
