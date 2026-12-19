/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.Martingale.FunctionalCLT
public import WantedExt.Biology.FitnessThresholdGlivenkoCantelliWanted

/-!
# Fluctuations of the empirical fitness distribution at the critical threshold

In the fitness-threshold ecosystem of `FitnessThresholdGlivenkoCantelliWanted`, the scaled
deviation `√n (F̂_n - F)` of the empirical fitness distribution from the `U[f_c, 1]` law satisfies
a functional central limit theorem in the Skorokhod space above the critical fitness `f_c`, jointly
with a reflected-Brownian limit at `f_c`. Its one-dimensional limits are Gaussian above `f_c`,
half-normal at `f_c`, and zero below `f_c`.
-/

@[expose] public section

namespace WantedExt.Biology.FitnessThresholdFluctuationsWanted

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.FitnessThresholdGlivenkoCantelliWanted MathlibExt.Probability.Martingale
open scoped NNReal

/-- The second moment `E(I₊²)` of the positive part of the increment law `μ`, where
`x₊ = max(x, 0)`, as a Bochner integral, so `0` when `I₊²` is not integrable.

Source: Iddo Ben-Ari, "An Empirical Process Interpretation of a Model of Species Survival",
arXiv:1210.1112 (2012), Section 1, formula for `g(f)` after Theorem 2. -/
noncomputable def posSecondMoment (μ : Measure ℤ) : ℝ :=
  ∫ x, ((x.toNat : ℕ) : ℝ) ^ 2 ∂μ

/-- The second moment `E(I₋²)` of the negative part of the increment law `μ`, where
`x₋ = max(-x, 0)`, as a Bochner integral, so `0` when `I₋²` is not integrable.

Source: Iddo Ben-Ari, "An Empirical Process Interpretation of a Model of Species Survival",
arXiv:1210.1112 (2012), Section 1, formula for `g(f)` after Theorem 2. -/
noncomputable def negSecondMoment (μ : Measure ℤ) : ℝ :=
  ∫ x, (((-x).toNat : ℕ) : ℝ) ^ 2 ∂μ

/-- The constant `σ₂ = √(f_c² E(I₊²) + E(I₋²))`, where `f_c` is the critical fitness.

Source: Iddo Ben-Ari, "An Empirical Process Interpretation of a Model of Species Survival",
arXiv:1210.1112 (2012), Section 1, definition of `σ₂ = σ(f_c I₊ - I₋)` before Lemma 2, which
writes it with variances; the source does not write it in second moments. -/
noncomputable def incrementSigma (μ : Measure ℤ) : ℝ :=
  √(criticalFitness μ ^ 2 * posSecondMoment μ + negSecondMoment μ)

/-- The constant `σ̃₁ = √(f_c (1 - f_c) E I₊)`, where `f_c` is the critical fitness and `E I₊`
is read as a real number, so `0` when it is infinite.

Source: Iddo Ben-Ari, "An Empirical Process Interpretation of a Model of Species Survival",
arXiv:1210.1112 (2012), Section 1, definition of `σ̃₁` before Lemma 2. -/
noncomputable def bridgeSigma (μ : Measure ℤ) : ℝ :=
  √(criticalFitness μ * (1 - criticalFitness μ) * (posMean μ).toReal)

/-- The constant `1 / ((1 - f_c) E I₊)`, where `f_c` is the critical fitness and `E I₊` is read
as a real number, so `0` when it is infinite, with `0⁻¹ = 0`.

Source: Iddo Ben-Ari, "An Empirical Process Interpretation of a Model of Species Survival",
arXiv:1210.1112 (2012), Theorem 2, whose prefactor is `1 / E I₊`; the source does not have the
factor `1 / (1 - f_c)`. -/
noncomputable def fluctuationNorm (μ : Measure ℤ) : ℝ :=
  ((1 - criticalFitness μ) * (posMean μ).toReal)⁻¹

/-- The function `g(f) = (1 / ((1 - f_c) E I₊)) √(f (1 - f) E I₊ + ((1 - f) / (1 - f_c))² σ₂²)`,
where `σ₂` is `incrementSigma μ`, `E I₊` is read as a real number, and `√x = 0` for `x < 0`.

Source: Iddo Ben-Ari, "An Empirical Process Interpretation of a Model of Species Survival",
arXiv:1210.1112 (2012), formula for `g(f)` after Theorem 2, which has the prefactor `1 / E I₊`
and `f_c² E(I₊²) + 2 f_c E I₊ E I₋ + E(I₋²)` in place of `σ₂²`. -/
noncomputable def fluctuationScale (μ : Measure ℤ) (f : ℝ) : ℝ :=
  fluctuationNorm μ * √(f * (1 - f) * (posMean μ).toReal +
    ((1 - f) / (1 - criticalFitness μ)) ^ 2 * incrementSigma μ ^ 2)

/-- The scaled deviation `√n (F̂_n(f) - F(f))` of the empirical fitness distribution from the
`U[f_c, 1]` distribution function, in the notation of `FitnessThresholdGlivenkoCantelliWanted`.

Source: Iddo Ben-Ari, "An Empirical Process Interpretation of a Model of Species Survival",
arXiv:1210.1112 (2012), Section 1 (`Δ̂_n = F̂_n - F`) and Theorem 2. -/
noncomputable def scaledDeviation {Ω : Type*} (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (μ : Measure ℤ) (n : ℕ) (f : unitInterval) (ω : Ω) : ℝ :=
  √(n : ℝ) * (empiricalCDF I U n f ω - limitCDF μ f)

/-- The process built from paths `w₁`, `w₃` and the critical fitness `c`,
`W̃₁(t) = ((1 - c) w₁(c t) - c (t (w₁(1) - w₁(c)) + √(1 - c) (w₃(t) - t w₃(1)))) / √(c (1 - c))`,
with `W̃₁ = 0` when `c = 0`, and with `√x = 0` for `x < 0` and `0⁻¹ = 0`.

Source: introduced here, for the process `W̃₁` of Iddo Ben-Ari, "An Empirical Process
Interpretation of a Model of Species Survival", arXiv:1210.1112 (2012), Section 1, which builds
`W̃₁` from `w₁` and the uniformly rotated blocks `([0, t] + U) mod 1` of an independent uniform
`U`, with no second Brownian motion. -/
noncomputable def coupledBrownian (w₁ w₃ : ℝ≥0 → ℝ) (c t : ℝ) : ℝ :=
  if c = 0 then 0
  else (√(c * (1 - c)))⁻¹ * ((1 - c) * w₁ (c * t).toNNReal -
    c * (t * (w₁ 1 - w₁ c.toNNReal) + √(1 - c) * (w₃ t.toNNReal - t * w₃ 1)))

/-- The reflection functional `Ψ(y) = y(1) - inf_{0 ≤ t ≤ 1} y(t)` of a path on `[0, 1]`, with
the infimum read as `0` for a path unbounded below.

Source: Iddo Ben-Ari, "An Empirical Process Interpretation of a Model of Species Survival",
arXiv:1210.1112 (2012), Section 1, definition of `Ψ` before Theorem 2. -/
noncomputable def reflectionGap (y : unitInterval → ℝ) : ℝ :=
  y 1 - ⨅ t, y t

/-- **Fluctuations of the empirical fitness distribution (Ben-Ari, arXiv:1210.1112, Theorem 2,
with corrected constants and coupling).** In the fitness-threshold ecosystem of
`FitnessThresholdGlivenkoCantelliWanted`, with i.i.d. `ℤ`-valued increments `I` of law `μ`,
independent `U[0,1]` fitness marks `U`, `E I₋ < E I₊` and `E(I²) < ∞`, write `F̂_n` for the
empirical fitness distribution, `F` for the `U[f_c, 1]` distribution function with
`f_c = E I₋ / E I₊`, and `√n (F̂_n - F)` for `scaledDeviation`. Then:

* (one-dimensional limits) for `f > f_c`, `√n (F̂_n(f) - F(f))` converges in distribution to
  `g(f) Z` with `Z` standard normal and `g = fluctuationScale μ`; at `f = f_c` it converges to
  `g(f_c) |Z|`;
* (below the threshold) for every `f₁ < f_c`, the supremum of `|√n (F̂_n(f) - F(f))|` over
  `f ∈ [0, f₁]` converges to `0` in probability;
* (functional CLT) let `W₁`, `W₂`, `W₃` be independent standard Brownian motions on a
  probability space `Ω'`; put `Br₁(f) = W₁(f) - f W₁(1)`, `W̃₁ = coupledBrownian W₁ W₃ f_c`,
  `Y_∞ = σ̃₁ W̃₁ + σ₂ W₂` with `σ̃₁ = bridgeSigma μ` and `σ₂ = incrementSigma μ`, and
  `c = 1 / ((1 - f_c) E I₊)`. Then for every `f₀ ∈ (f_c, 1]` the pair
  `(√n (F̂_n - F)` restricted to `[f₀, 1]`, `√n F̂_n(f_c))` converges in distribution in
  `D([f₀, 1]) × ℝ` to `c (√(E I₊) Br₁ + (1 - F) σ₂ W₂(1), Ψ(Y_∞))`, where `Ψ = reflectionGap`.
  Here `D([f₀, 1])` is the Skorokhod space with the J1 topology, represented as
  `SkorokhodSpace (1 - f₀)` through `f = f₀ + t`;
* (non-tightness) if `f_c > 0`, the laws of the paths `√n (F̂_n - F)` are not tight in
  `D([0, 1])`, nor are those of their restrictions to `D([f_c, 1])` (represented as
  `SkorokhodSpace (1 - f_c)` through `f = f_c + t`).

The paths `√n (F̂_n - F)` are step functions of `f` and so càdlàg; each existential packages them,
with their values fixed, as random elements of the Skorokhod space. A real argument `x` of a
fitness function is read as the point `Set.projIcc 0 1 _ x` of `[0, 1]`, which is `x` itself for
the arguments used. Brownian motion is Mathlib's `IsBrownianReal`, with almost surely continuous
paths, and the limit pair is identified up to almost sure equality.

The source writes the prefactor `1 / E I₊` in Theorem 2, and in `g(f)` the term
`f_c² E(I₊²) + 2 f_c E I₊ E I₋ + E(I₋²)` in place of `σ₂²`. The source builds `W̃₁` from `W₁`
and a uniformly rotated block of its increments; the statement uses `coupledBrownian` instead.
The source does not prove the statement with these constants or this `W̃₁`. The source states
the one-dimensional limits, the limit below the threshold and the non-tightness after Theorem 2
as consequences; it states the non-tightness without a condition on `f_c`, and the statement
assumes `f_c > 0` for it.

Source: Iddo Ben-Ari, "An Empirical Process Interpretation of a Model of Species Survival",
arXiv:1210.1112 (2012), Section 1 (definition of `W̃₁`, Lemma 2, Theorem 2 and the discussion
after it), https://doi.org/10.48550/arXiv.1210.1112. Published version: Stochastic Processes and
their Applications 123(2) (2013), 475–489, https://doi.org/10.1016/j.spa.2012.09.009. -/
public theorem_wanted empiricalFitness_fluctuations
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (hI : ∀ n, HasLaw (I n) μ P)
    (hU : ∀ j i, HasLaw (U j i) volume P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × ℕ) => ℤ ⊕ unitInterval)
      (fun k => match k with
      | .inl n => fun ω => Sum.inl (I n ω)
      | .inr (j, i) => fun ω => Sum.inr (U j i ω)) P)
    (hmoment : negMean μ < posMean μ)
    (hsq : Integrable (fun x : ℤ => (x : ℝ) ^ 2) μ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (W₁ W₂ W₃ : ℝ≥0 → Ω' → ℝ)
    (hW₁ : IsBrownianReal W₁ P') (hW₂ : IsBrownianReal W₂ P') (hW₃ : IsBrownianReal W₃ P')
    (hW : iIndepFun ![fun ω t => W₁ t ω, fun ω t => W₂ t ω, fun ω t => W₃ t ω] P') :
    (∀ f : unitInterval, criticalFitness μ < f →
      TendstoInDistribution (fun n => scaledDeviation I U μ n f) atTop
        (fun x : ℝ => fluctuationScale μ f * x) (fun _ => P) (gaussianReal 0 1)) ∧
    (∀ f : unitInterval, (f : ℝ) = criticalFitness μ →
      TendstoInDistribution (fun n => scaledDeviation I U μ n f) atTop
        (fun x : ℝ => fluctuationScale μ f * |x|) (fun _ => P) (gaussianReal 0 1)) ∧
    (∀ f₁ : ℝ, f₁ < criticalFitness μ →
      TendstoInMeasure P
        (fun n ω => ⨆ f : {f : unitInterval // (f : ℝ) ≤ f₁}, |scaledDeviation I U μ n f ω|)
        atTop (fun _ => 0)) ∧
    (∀ f₀ : ℝ, criticalFitness μ < f₀ → f₀ ≤ 1 →
      ∃ X : ℕ → Ω → SkorokhodSpace (1 - f₀) × ℝ, ∃ Z : Ω' → SkorokhodSpace (1 - f₀) × ℝ,
        (∀ n ω (t : Set.Icc (0 : ℝ) (1 - f₀)),
          (X n ω).1 t = scaledDeviation I U μ n (Set.projIcc 0 1 zero_le_one (f₀ + t)) ω) ∧
        (∀ n ω, (X n ω).2 =
          √(n : ℝ) * empiricalCDF I U n (Set.projIcc 0 1 zero_le_one (criticalFitness μ)) ω) ∧
        (∀ᵐ ω' ∂P',
          (∀ t : Set.Icc (0 : ℝ) (1 - f₀),
            (Z ω').1 t = fluctuationNorm μ *
              (√(posMean μ).toReal * (W₁ (f₀ + t).toNNReal ω' - (f₀ + t) * W₁ 1 ω') +
                (1 - limitCDF μ (Set.projIcc 0 1 zero_le_one (f₀ + t))) *
                  incrementSigma μ * W₂ 1 ω')) ∧
          (Z ω').2 = fluctuationNorm μ * reflectionGap (fun s =>
            bridgeSigma μ *
                coupledBrownian (fun r => W₁ r ω') (fun r => W₃ r ω') (criticalFitness μ) s +
              incrementSigma μ * W₂ (s : ℝ).toNNReal ω')) ∧
        TendstoInDistribution X atTop Z (fun _ => P) P') ∧
    (0 < criticalFitness μ →
      (∃ X : ℕ → Ω → SkorokhodSpace 1,
        (∀ n, AEMeasurable (X n) P) ∧
        (∀ n ω (t : Set.Icc (0 : ℝ) 1), X n ω t = scaledDeviation I U μ n t ω) ∧
        ¬ IsTightMeasureSet (Set.range fun n => P.map (X n))) ∧
      (∃ X : ℕ → Ω → SkorokhodSpace (1 - criticalFitness μ),
        (∀ n, AEMeasurable (X n) P) ∧
        (∀ n ω (t : Set.Icc (0 : ℝ) (1 - criticalFitness μ)), X n ω t =
          scaledDeviation I U μ n (Set.projIcc 0 1 zero_le_one (criticalFitness μ + t)) ω) ∧
        ¬ IsTightMeasureSet (Set.range fun n => P.map (X n))))

end WantedExt.Biology.FitnessThresholdFluctuationsWanted
