/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Covariance of integrals of bounded random processes

Let `X : α → Ω → ℝ` and `Y : β → Ω → ℝ` be real random processes indexed by measurable spaces
`α` and `β`, jointly measurable in the index and the outcome and bounded, and let `ν₁`, `ν₂` be
finite measures on `α` and `β`. Under a probability measure `μ`, the covariance of the integrals
`∫ X a dν₁(a)` and `∫ Y b dν₂(b)` is the double integral of the covariance function:

`cov[∫ X a dν₁(a), ∫ Y b dν₂(b)] = ∫ ∫ cov[X a, Y b] dν₂(b) dν₁(a)`.

The proof exchanges the expectation and the integrals over the index spaces (Fubini's theorem),
which the boundedness and the joint measurability allow. In particular the variance of
`∫ X a dν(a)` is `∫ ∫ cov[X a, X b] dν(b) dν(a)`: with `ν` Lebesgue measure on an interval, this
is the variance of the time integral of a process in terms of its covariance function.

## Main results

* `ProbabilityTheory.covariance_integral_integral`: the covariance of two integrals.
* `ProbabilityTheory.variance_integral`: the variance of one integral.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω α β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure Ω} {ν₁ : Measure α} {ν₂ : Measure β}

private lemma integrable_of_abs_le {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    [IsFiniteMeasure ρ] {f : γ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hC x)

private lemma memLp_two_of_abs_le {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    [IsFiniteMeasure ρ] {f : γ → ℝ} (hf : AEStronglyMeasurable f ρ) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : MemLp f 2 ρ :=
  MemLp.of_bound hf C (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hC x)

private lemma abs_integral_le_of_abs_le {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    [IsFiniteMeasure ρ] {f : γ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂ρ| ≤ C * ρ.real Set.univ := by
  have := norm_integral_le_of_norm_le_const (μ := ρ) (f := f) (C := C)
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
  simpa [Real.norm_eq_abs] using this

private lemma abs_mul_le_of_abs_le {a b C D : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ D) :
    |a * b| ≤ C * D := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- **Covariance of integrals of bounded processes**: let `X : α → Ω → ℝ` and `Y : β → Ω → ℝ`
be jointly measurable (`Function.uncurry X` and `Function.uncurry Y` are measurable on `α × Ω`
and `β × Ω`) with `|X a ω| ≤ C` and `|Y b ω| ≤ D` for all indices and outcomes, let `μ` be a
probability measure and `ν₁`, `ν₂` finite measures. Then
`cov[fun ω => ∫ a, X a ω ∂ν₁, fun ω => ∫ b, Y b ω ∂ν₂; μ] = ∫ a, ∫ b, cov[X a, Y b; μ] ∂ν₂ ∂ν₁`.
-/
theorem covariance_integral_integral [IsProbabilityMeasure μ] [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] {X : α → Ω → ℝ} {Y : β → Ω → ℝ}
    (hX : Measurable (Function.uncurry X)) (hY : Measurable (Function.uncurry Y))
    {C D : ℝ} (hXC : ∀ a ω, |X a ω| ≤ C) (hYD : ∀ b ω, |Y b ω| ≤ D) :
    cov[fun ω => ∫ a, X a ω ∂ν₁, fun ω => ∫ b, Y b ω ∂ν₂; μ] =
      ∫ a, ∫ b, cov[X a, Y b; μ] ∂ν₂ ∂ν₁ := by
  have hXa : ∀ a, Measurable (X a) := fun a => hX.comp measurable_prodMk_left
  have hYb : ∀ b, Measurable (Y b) := fun b => hY.comp measurable_prodMk_left
  have hXsw : Measurable (fun p : Ω × α => X p.2 p.1) :=
    hX.comp (measurable_snd.prodMk measurable_fst)
  have hYsw : Measurable (fun p : Ω × β => Y p.2 p.1) :=
    hY.comp (measurable_snd.prodMk measurable_fst)
  set I : Ω → ℝ := fun ω => ∫ a, X a ω ∂ν₁ with hI
  set J : Ω → ℝ := fun ω => ∫ b, Y b ω ∂ν₂ with hJ
  have hIL : MemLp I 2 μ :=
    memLp_two_of_abs_le hXsw.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (fun ω => abs_integral_le_of_abs_le (fun a => hXC a ω))
  have hJL : MemLp J 2 μ :=
    memLp_two_of_abs_le hYsw.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (fun ω => abs_integral_le_of_abs_le (fun b => hYD b ω))
  rw [covariance_eq_sub hIL hJL]
  have hcov : ∀ a b, cov[X a, Y b; μ] =
      (∫ ω, X a ω * Y b ω ∂μ) - (∫ ω, X a ω ∂μ) * ∫ ω, Y b ω ∂μ := fun a b =>
    covariance_eq_sub (memLp_two_of_abs_le (hXa a).aestronglyMeasurable (hXC a))
      (memLp_two_of_abs_le (hYb b).aestronglyMeasurable (hYD b))
  simp_rw [hcov]
  -- measurability and bounds of the expectations as functions of the indices
  have hXY : Measurable (fun q : (α × β) × Ω => X q.1.1 q.2 * Y q.1.2 q.2) :=
    (hX.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hY.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hEXY : Measurable (fun p : α × β => ∫ ω, X p.1 ω * Y p.2 ω ∂μ) :=
    hXY.stronglyMeasurable.integral_prod_right'.measurable
  have hEXYb : ∀ p : α × β, |∫ ω, X p.1 ω * Y p.2 ω ∂μ| ≤ C * D := fun p => by
    simpa using abs_integral_le_of_abs_le (ρ := μ)
      (fun ω => abs_mul_le_of_abs_le (hXC p.1 ω) (hYD p.2 ω))
  have hEX : Measurable (fun a => ∫ ω, X a ω ∂μ) :=
    hX.stronglyMeasurable.integral_prod_right'.measurable
  have hEY : Measurable (fun b => ∫ ω, Y b ω ∂μ) :=
    hY.stronglyMeasurable.integral_prod_right'.measurable
  have hEXb : ∀ a, |∫ ω, X a ω ∂μ| ≤ C := fun a => by
    simpa using abs_integral_le_of_abs_le (ρ := μ) (fun ω => hXC a ω)
  have hEYb : ∀ b, |∫ ω, Y b ω ∂μ| ≤ D := fun b => by
    simpa using abs_integral_le_of_abs_le (ρ := μ) (fun ω => hYD b ω)
  -- split the double integral of the covariance
  have hprod : Integrable (fun p : α × β => ∫ ω, X p.1 ω * Y p.2 ω ∂μ) (ν₁.prod ν₂) :=
    integrable_of_abs_le hEXY hEXYb
  have hinner : ∀ a, ∫ b, ((∫ ω, X a ω * Y b ω ∂μ) - (∫ ω, X a ω ∂μ) * ∫ ω, Y b ω ∂μ) ∂ν₂ =
      (∫ b, ∫ ω, X a ω * Y b ω ∂μ ∂ν₂) - (∫ ω, X a ω ∂μ) * ∫ b, ∫ ω, Y b ω ∂μ ∂ν₂ := fun a => by
    rw [integral_sub (integrable_of_abs_le (f := fun b => ∫ ω, X a ω * Y b ω ∂μ)
      (hEXY.comp measurable_prodMk_left) (fun b => hEXYb (a, b)))
      ((integrable_of_abs_le hEY hEYb).const_mul _), integral_const_mul]
  simp_rw [hinner]
  rw [integral_sub hprod.integral_prod_left ((integrable_of_abs_le hEX hEXb).mul_const _),
    integral_mul_const]
  -- identify each term with an expectation over `Ω`
  have hEI : ∫ ω, I ω ∂μ = ∫ a, ∫ ω, X a ω ∂μ ∂ν₁ :=
    integral_integral_swap (integrable_of_abs_le (f := Function.uncurry fun ω a => X a ω) hXsw
      (fun p => hXC p.2 p.1))
  have hEJ : ∫ ω, J ω ∂μ = ∫ b, ∫ ω, Y b ω ∂μ ∂ν₂ :=
    integral_integral_swap (integrable_of_abs_le (f := Function.uncurry fun ω b => Y b ω) hYsw
      (fun p => hYD p.2 p.1))
  have hEIJ : ∫ ω, (I * J) ω ∂μ = ∫ a, ∫ b, ∫ ω, X a ω * Y b ω ∂μ ∂ν₂ ∂ν₁ := by
    have h1 : ∀ ω, (I * J) ω = ∫ p : α × β, X p.1 ω * Y p.2 ω ∂(ν₁.prod ν₂) := fun ω =>
      (integral_prod_mul (fun a => X a ω) (fun b => Y b ω)).symm
    simp_rw [h1]
    rw [integral_integral_swap, integral_prod _ hprod]
    exact integrable_of_abs_le (f := Function.uncurry fun (ω : Ω) (p : α × β) => X p.1 ω * Y p.2 ω)
      ((hX.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
        (hY.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
      (fun q => abs_mul_le_of_abs_le (hXC q.2.1 q.1) (hYD q.2.2 q.1))
  rw [hEI, hEJ, hEIJ]

/-- **Variance of the integral of a bounded process**: let `X : α → Ω → ℝ` be jointly
measurable (`Function.uncurry X` is measurable on `α × Ω`) with `|X a ω| ≤ C` for all `a` and
`ω`, let `μ` be a probability measure and `ν` a finite measure. Then
`Var[fun ω => ∫ a, X a ω ∂ν; μ] = ∫ a, ∫ b, cov[X a, X b; μ] ∂ν ∂ν`. -/
theorem variance_integral [IsProbabilityMeasure μ] {ν : Measure α} [IsFiniteMeasure ν]
    {X : α → Ω → ℝ} (hX : Measurable (Function.uncurry X)) {C : ℝ}
    (hXC : ∀ a ω, |X a ω| ≤ C) :
    Var[fun ω => ∫ a, X a ω ∂ν; μ] = ∫ a, ∫ b, cov[X a, X b; μ] ∂ν ∂ν := by
  have hXsw : Measurable (fun p : Ω × α => X p.2 p.1) :=
    hX.comp (measurable_snd.prodMk measurable_fst)
  rw [← covariance_self hXsw.stronglyMeasurable.integral_prod_right'.measurable.aemeasurable,
    covariance_integral_integral hX hX hXC hXC]

end ProbabilityTheory
