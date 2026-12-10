/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

/-!
# Glivenko–Cantelli theorem for the fitness-threshold ecosystem

When `E I₋ < E I₊`, the empirical fitness distribution of the Michael–Volkov generalization
of the Guiol–Machado–Schinazi species-survival model converges uniformly, almost surely, to the
uniform law on `[f_c, 1]`.
-/

@[expose] public section

namespace WantedExt.Biology.FitnessThresholdGlivenkoCantelliWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- The mean positive part `E I₊` of the increment law `μ`, where `x₊ = max(x, 0)`, as an
extended nonnegative real, so an infinite positive mean is the value `+∞`. -/
noncomputable def posMean (μ : Measure ℤ) : ℝ≥0∞ :=
  ∫⁻ x, ((x.toNat : ℕ) : ℝ≥0∞) ∂μ

/-- The mean negative part `E I₋` of the increment law `μ`, where `x₋ = max(-x, 0)`, as an
extended nonnegative real. -/
noncomputable def negMean (μ : Measure ℤ) : ℝ≥0∞ :=
  ∫⁻ x, (((-x).toNat : ℕ) : ℝ≥0∞) ∂μ

/-- The critical fitness `f_c = E I₋ / E I₊`. Under the hypothesis `E I₋ < E I₊` of Ben-Ari
(arXiv:1210.1112) this lies in `[0, 1)`; with `E I₊ = ∞` (hence `E I₋ < ∞`) the extended
quotient is `0`, so `f_c = 0`. -/
noncomputable def criticalFitness (μ : Measure ℤ) : ℝ :=
  (negMean μ / posMean μ).toReal

/-- The number `C_j(f)` of members born at step `j ≥ 1` with fitness at most `f`:
among the `(I_j)₊` newborns, those whose fitness mark `U j i` is at most `f`.
With `(I_j)₊ = 0` (no births at step `j`) the count is `0`. Ben-Ari (arXiv:1210.1112) draws
all fitness marks from one `U[0,1]` stream, while here they are indexed by step and newborn;
that the two give the same joint law of the birth counts is a modelling remark, not proved
here. -/
noncomputable def birthCount {Ω : Type*} (I : ℕ → Ω → ℤ)
    (U : ℕ → ℕ → Ω → unitInterval) (j : ℕ) (f : unitInterval) (ω : Ω) : ℕ := by
  classical
  exact ((Finset.range (I j ω).toNat).filter (fun i => U j i ω ≤ f)).card

/-- The walk `S_n(f) = ∑_{0<j≤n} (C_j(f) - (I_j)₋)`, with `S_0(f) = 0`. -/
noncomputable def partialSum {Ω : Type*} (I : ℕ → Ω → ℤ)
    (U : ℕ → ℕ → Ω → unitInterval) (n : ℕ) (f : unitInterval) (ω : Ω) : ℤ :=
  ∑ j ∈ Finset.Icc 1 n,
    ((birthCount I U j f ω : ℤ) - (((-(I j ω)).toNat : ℕ) : ℤ))

/-- The running minimum `M_n(f)`, with `M_0(f) = 0` and
`M_{n+1}(f) = min (M_n(f)) (S_{n+1}(f))`, hence the minimum of `S_k(f)` over
`0 ≤ k ≤ n`. -/
noncomputable def runningMin {Ω : Type*} (I : ℕ → Ω → ℤ)
    (U : ℕ → ℕ → Ω → unitInterval) (f : unitInterval) (ω : Ω) : ℕ → ℤ
  | 0 => 0
  | n + 1 => min (runningMin I U f ω n) (partialSum I U (n + 1) f ω)

/-- The number `L_n(f)` of members at time `n` with fitness at most `f`, via the
reflected-walk representation `L_n(f) = S_n(f) - M_n(f)` (Ben-Ari, arXiv:1210.1112,
Lemma 1). At `f = 1` this is the population size `X_n`, since every fitness mark lies in
`[0,1]`, as the paper remarks after its recursion (1). -/
noncomputable def levelCount {Ω : Type*} (I : ℕ → Ω → ℤ)
    (U : ℕ → ℕ → Ω → unitInterval) (n : ℕ) (f : unitInterval) (ω : Ω) : ℤ :=
  partialSum I U n f ω - runningMin I U f ω n

/-- The empirical fitness distribution `F̂_n(f) = L_n(f) / X_n`, with `X_n` the
population size `L_n(1)`, and `0` when `X_n = 0`. -/
noncomputable def empiricalCDF {Ω : Type*} (I : ℕ → Ω → ℤ)
    (U : ℕ → ℕ → Ω → unitInterval) (n : ℕ) (f : unitInterval) (ω : Ω) : ℝ :=
  if levelCount I U n 1 ω = 0 then 0
  else (levelCount I U n f ω : ℝ) / (levelCount I U n 1 ω : ℝ)

/-- The distribution function `F(f) = (min(f, 1) - f_c)₊ / (1 - f_c)` of the `U[f_c, 1]` law,
with `F := 0` when `f_c = 1`. The denominator is positive when `f_c < 1`, which follows from
the hypothesis `E I₋ < E I₊` of Ben-Ari (arXiv:1210.1112). -/
noncomputable def limitCDF (μ : Measure ℤ) (f : unitInterval) : ℝ :=
  max (min (f : ℝ) 1 - criticalFitness μ) 0 / (1 - criticalFitness μ)

/-- **Glivenko–Cantelli theorem for the fitness-threshold ecosystem (Ben-Ari,
arXiv:1210.1112, Theorem 1).** In the Michael–Volkov generalization of the
Guiol–Machado–Schinazi model of species survival, with i.i.d. `ℤ`-valued increments `I` of law
`μ` and independent `U[0,1]` fitness marks `U` at every birth, assume `E I₋ < E I₊ ≤ ∞`. Then the
empirical fitness distribution `F̂_n` converges uniformly on `[0,1]` to the
distribution function `F` of the `U[f_c, 1]` law, almost surely:
`lim_n sup_f |F̂_n(f) - F(f)| = 0`. The surviving fitnesses are asymptotically
uniform above the sharp threshold `f_c = E I₋ / E I₊`. As background, the source remarks that
under this hypothesis the population size tends to infinity almost surely; the statement does
not include this.

Steps are numbered from `1` as in the source; the `0`-indexed copies `I 0` and
`U 0` are further independent copies unused by the construction. Count
definitions are totalized at degenerate parameters, as noted above.

Source: Iddo Ben-Ari, "An Empirical Process Interpretation of a Model of Species
Survival", arXiv:1210.1112 (2012), Sections 1–2, Lemma 1 (reflected-walk
representation) and Theorem 1 (Glivenko–Cantelli analog),
https://doi.org/10.48550/arXiv.1210.1112. Published version: Stochastic
Processes and their Applications 123(2) (2013), 475–489,
https://doi.org/10.1016/j.spa.2012.09.009. -/
public theorem_wanted tendsto_empiricalFitness_uniform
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
    (hmoment : negMean μ < posMean μ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n => ⨆ f : unitInterval, |empiricalCDF I U n f ω - limitCDF μ f|)
      atTop (𝓝 0)

end WantedExt.Biology.FitnessThresholdGlivenkoCantelliWanted
