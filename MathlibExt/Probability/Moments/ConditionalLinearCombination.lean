/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Linear combinations with conditionally orthogonal factors

Random weights may depend on the conditioning information. Orthogonality is imposed on raw
conditional second moments, not inferred from uncorrelated squares or exchangeability.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- A finite family `Z` has diagonal conditional raw second moments `v` on `s` if `m` is a
sub-σ-algebra, each `Z i` on `s` is square integrable, and `E[Z i · Z j | m]` is almost surely
`v i` for `i = j` and zero otherwise, under the given finite measure `μ`. Finiteness makes the
restriction of `μ` to `m` σ-finite, so the conditional expectation is genuine. No centering is
required.

Sources: derived here from the diagonal moment condition in the expression-mediated heritability
model of Yao, O'Connor, Price and Gusev (2020), Methods, doi:10.1038/s41588-020-0625-2. -/
structure HasDiagonalCondMoments {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] (m : MeasurableSpace Ω) [DecidableEq ι] (s : Finset ι)
    (Z : ι → Ω → ℝ) (v : ι → ℝ) : Prop where
  /-- The conditioning σ-algebra `m` is contained in the ambient σ-algebra.

Sources: Yao et al. (2020), Methods, doi:10.1038/s41588-020-0625-2; conditioning information. -/
  le : m ≤ mΩ
  /-- For every index in `s`, the factor belongs to `L²(μ)`.

Sources: Yao et al. (2020), Methods, doi:10.1038/s41588-020-0625-2; moment hypotheses. -/
  memLp : ∀ i ∈ s, MemLp (Z i) 2 μ
  /-- For indices `i,j ∈ s`, the conditional mean of their product given `m` is almost surely
  `v i` on the diagonal and zero off it. The underlying measure is finite, hence σ-finite on `m`.

Sources: Yao et al. (2020), Methods, doi:10.1038/s41588-020-0625-2; explicit raw moments. -/
  gram : ∀ i ∈ s, ∀ j ∈ s, μ[Z i * Z j | m] =ᵐ[μ] fun _ => if i = j then v i else 0

namespace HasDiagonalCondMoments

private lemma integral_mul_of_condExp_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} {f g : Ω → ℝ} {c : ℝ} (hm : m ≤ mΩ)
    (hf : AEStronglyMeasurable[m] f μ) (hg : Integrable g μ) (hfg : Integrable (f * g) μ)
    (hc : μ[g | m] =ᵐ[μ] fun _ => c) : (∫ ω, (f * g) ω ∂μ) = (∫ ω, f ω ∂μ) * c := by
  rw [← integral_condExp (f := f * g) hm]
  calc
    _ = ∫ ω, f ω * c ∂μ := integral_congr_ae <|
      (condExp_mul_of_aestronglyMeasurable_left hf hfg hg).trans <|
        hc.mono fun ω hω => congrArg (f ω * ·) hω
    _ = _ := integral_mul_const c f

/-- For a finite measure `μ`, suppose the real factors `Z i` on the finite set `s` are in `L²`
with conditional raw second moments given a sub-σ-algebra `m` equal to `v i` on the diagonal and
zero off it. If `a i` is a real `m`-a.e. strongly measurable weight and `a i · Z i` is in `L²`
for every `i ∈ s`, the integral of `(∑ i ∈ s, a i · Z i)²` is `∑ i ∈ s, (∫ (a i)²) * v i`.
This uses the Bochner integral, which is zero for a nonintegrable squared weight.

Sources: derived here by conditioning the expansion of the square; cf. Yao et al. (2020),
Methods, “Definition of h²med”, doi:10.1038/s41588-020-0625-2. -/
theorem integral_sq_sum_mul {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} [DecidableEq ι] {s : Finset ι}
    {Z a : ι → Ω → ℝ} {v : ι → ℝ}
    (h : HasDiagonalCondMoments μ m s Z v)
    (ha : ∀ i ∈ s, AEStronglyMeasurable[m] (a i) μ) (haZ : ∀ i ∈ s, MemLp (a i * Z i) 2 μ) :
    (∫ ω, (∑ i ∈ s, a i ω * Z i ω) ^ 2 ∂μ) = ∑ i ∈ s, (∫ ω, a i ω ^ 2 ∂μ) * v i := by
  have cross (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      (∫ ω, (a i ω * Z i ω) * (a j ω * Z j ω) ∂μ) =
        if i = j then (∫ ω, a i ω ^ 2 ∂μ) * v i else 0 := by
    have he : (a i * Z i) * (a j * Z j) = (a i * a j) * (Z i * Z j) := by ac_rfl
    change (∫ ω, ((a i * Z i) * (a j * Z j)) ω ∂μ) = _
    rw [he, integral_mul_of_condExp_const h.le ((ha i hi).mul (ha j hj))
      ((h.memLp i hi).integrable_mul (h.memLp j hj))
      (he ▸ (haZ i hi).integrable_mul (haZ j hj)) (h.gram i hi j hj)]
    split <;> simp_all only [Pi.mul_apply, pow_two, mul_zero]
  have hp (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      Integrable (fun ω => (a i ω * Z i ω) * (a j ω * Z j ω)) μ :=
    (haZ i hi).integrable_mul (haZ j hj)
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum s (fun i hi => integrable_finsetSum s
    (hp i hi))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum s (hp i hi)]
  calc
    _ = ∑ j ∈ s, if i = j then (∫ ω, a i ω ^ 2 ∂μ) * v i else 0 :=
      Finset.sum_congr rfl (cross i hi)
    _ = _ := by simp [hi, pow_two]

/-- Under a finite measure, let the real factors indexed by `s` be square integrable, with zero
conditional means and diagonal conditional second moments `v i` given a sub-σ-algebra `m`.
For real `m`-a.e. strongly measurable weights `a i` such that every `a i · Z i` on `s` belongs to
`L²`, the variance of `∑ i ∈ s, a i · Z i` equals `∑ i ∈ s, E[(a i)²] * v i`. Expectations here
are unnormalized integrals, with Lean's zero value for a nonintegrable squared weight.

Sources: derived here by conditional centering and expansion of the square; cf. Yao et al.
(2020), Methods, “Definition of h²med”, doi:10.1038/s41588-020-0625-2. -/
theorem variance_sum_mul {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} [DecidableEq ι] {s : Finset ι}
    {Z a : ι → Ω → ℝ} {v : ι → ℝ}
    (h : HasDiagonalCondMoments μ m s Z v)
    (hzero : ∀ i ∈ s, μ[Z i | m] =ᵐ[μ] 0) (ha : ∀ i ∈ s, AEStronglyMeasurable[m] (a i) μ)
    (haZ : ∀ i ∈ s, MemLp (a i * Z i) 2 μ) :
    Var[fun ω => ∑ i ∈ s, a i ω * Z i ω; μ] = ∑ i ∈ s, (∫ ω, a i ω ^ 2 ∂μ) * v i := by
  have hz (i : ι) (hi : i ∈ s) : (∫ ω, (a i * Z i) ω ∂μ) = 0 := by
    rw [integral_mul_of_condExp_const (c := 0) h.le (ha i hi) ((h.memLp i hi).integrable (by simp))
      ((haZ i hi).integrable (by simp)) (hzero i hi), mul_zero]
  have hmean : (∫ ω, ∑ i ∈ s, (a i * Z i) ω ∂μ) = 0 := by
    rw [integral_finsetSum s (fun i hi => (haZ i hi).integrable (by simp))]
    exact Finset.sum_eq_zero hz
  change Var[fun ω => ∑ i ∈ s, (a i * Z i) ω; μ] = _
  rw [variance_eq_integral (memLp_finsetSum s haZ).aemeasurable]
  simp only [hmean, sub_zero]
  exact h.integral_sq_sum_mul ha haZ

end HasDiagonalCondMoments

end ProbabilityTheory
