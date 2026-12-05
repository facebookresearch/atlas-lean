/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialGeometricSum
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-!
# Tests for negative binomial laws as sums of geometric counts

Concrete masses of `negBinomialPMF` at natural shapes (inside the support, the shape `0` point mass,
the shape `1` geometric mass, the edge `p = 1`), the convolution identity at a concrete point
computed from the antidiagonal tuples, the empty tuple, the product of two `geometricMeasure`s, and
the independent-counts theorem instantiated on `Measure.infinitePi` of geometric laws, which shows
that its hypotheses can be met.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace MathlibExtTest.Probability.Distributions.NegativeBinomialGeometricSum

/-- Shape `3`, `n = 2`, `p = 1/2`: `C(4, 2) (1/2)^3 (1/2)^2 = 3/16`. -/
example : negBinomialPMF (3 : ℕ) (1 / 2) 2 = 3 / 16 := by
  rw [negBinomialPMF_natCast_eq_choose]
  norm_num [Nat.choose]

/-- Shape `2`, `n = 3`, `p = 1/3`: `C(4, 3) (1/3)^2 (2/3)^3 = 32/243`. -/
example : negBinomialPMF (2 : ℕ) (1 / 3) 3 = 32 / 243 := by
  rw [negBinomialPMF_natCast_eq_choose]
  norm_num [Nat.choose]

/-- The mass of no failures is `p ^ N`: `(1/3)^2 = 1/9`. -/
example : negBinomialPMF (2 : ℕ) (1 / 3) 0 = 1 / 9 := by
  rw [negBinomialPMF_natCast_zero]
  norm_num

/-- Shape `0`: mass `1` at `0` and `0` elsewhere, for any `p`. -/
example (p : ℝ) : negBinomialPMF 0 p 0 = 1 ∧ negBinomialPMF 0 p 2 = 0 := by
  simp [negBinomialPMF_zero_left]

/-- Shape `1` is geometric: `(3/4)^2 (1/4) = 9/64`. -/
example : negBinomialPMF 1 (1 / 4) 2 = 9 / 64 := by
  rw [negBinomialPMF_one_left]
  norm_num

/-- At `p = 1` all mass sits at `0`: shape `2`, `n = 1` has mass `0` and `n = 0` mass `1`. -/
example : negBinomialPMF (2 : ℕ) 1 1 = 0 ∧ negBinomialPMF (2 : ℕ) 1 0 = 1 := by
  constructor <;> rw [negBinomialPMF_natCast_eq_choose] <;> norm_num

/-- The convolution of two geometric masses with `p = 1/2` at `n = 2`, computed over the three
tuples `![0, 2]`, `![1, 1]`, `![2, 0]`: `3/16`, the shape `2` mass. -/
example : ∑ d ∈ Finset.Nat.antidiagonalTuple 2 2, ∏ i, (1 - (1 / 2 : ℝ)) ^ d i * (1 / 2) =
    3 / 16 := by
  simp [Finset.Nat.antidiagonalTuple_two, Finset.Nat.antidiagonal_succ, Fin.prod_univ_two]
  norm_num

/-- The same sum through `sum_antidiagonalTuple_prod_geometric`. -/
example : ∑ d ∈ Finset.Nat.antidiagonalTuple 2 2, ∏ i, (1 - (1 / 2 : ℝ)) ^ d i * (1 / 2) =
    3 / 16 := by
  rw [sum_antidiagonalTuple_prod_geometric, negBinomialPMF_natCast_eq_choose]
  norm_num [Nat.choose]

/-- With no factors (`N = 0`) the sum is `1` at `n = 0` and empty at `n = 1`. -/
example (p : ℝ) : ∑ d ∈ Finset.Nat.antidiagonalTuple 0 0, ∏ i, (1 - p) ^ d i * p = 1 ∧
    ∑ d ∈ Finset.Nat.antidiagonalTuple 0 1, ∏ i, (1 - p) ^ d i * p = 0 := by
  simp

/-- The success probability `1/2` as a point of the unit interval. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Under the product of two `geometricMeasure (1/2)` laws, the coordinate sum is `1` with
probability `C(2, 1) (1/2)^2 (1/2) = 1/4`. -/
example : (Measure.pi fun _ : Fin 2 => geometricMeasure half).real {y | ∑ i, y i = 1} =
    1 / 4 := by
  rw [measureReal_pi_geometricMeasure_sum (by simp [half, ← Subtype.coe_ne_coe]),
    negBinomialPMF_natCast_eq_choose]
  norm_num [half, Nat.choose]

/-- The coordinates of `Measure.infinitePi (fun _ => geometricMeasure half)` meet the hypotheses
of `measureReal_sum_eq_negBinomialPMF`; three of them sum to `0` with probability `1/8`. -/
example : (Measure.infinitePi fun _ : ℕ => geometricMeasure half).real
    {ω | ∑ i ∈ range 3, ω i = 0} = 1 / 8 := by
  have hind : iIndepFun (fun i (ω : ℕ → ℕ) => ω i)
      (Measure.infinitePi fun _ : ℕ => geometricMeasure half) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have hlaw : ∀ i d, (Measure.infinitePi fun _ : ℕ => geometricMeasure half).real
      ((fun ω : ℕ → ℕ => ω i) ⁻¹' {d}) = (1 - (1 / 2 : ℝ)) ^ d * (1 / 2) := by
    intro i d
    rw [← map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton d),
      Measure.infinitePi_map_eval, geometricMeasure_real_singleton (by
        simp [half, ← Subtype.coe_ne_coe])]
    rfl
  rw [measureReal_sum_eq_negBinomialPMF (fun i => measurable_pi_apply i) hind hlaw,
    negBinomialPMF_natCast_zero]
  norm_num

end MathlibExtTest.Probability.Distributions.NegativeBinomialGeometricSum
