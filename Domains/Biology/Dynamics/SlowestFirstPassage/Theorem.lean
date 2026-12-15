/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SlowestFirstPassage.Centering
public import Domains.Biology.Dynamics.SlowestFirstPassage.JointCDF
public import Domains.Biology.Dynamics.SlowestFirstPassage.LimitLaw
public import Domains.Biology.Dynamics.SlowestFirstPassage.WeakConvergence
public import CSLibExt.Bioinformatics.Alignment.ScoreSignificance.TwoSequence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Gumbel-type limits of the slowest first-passage times

The proof of `slowest_firstPassage_limits`: the binomial law of the order statistics, the
Lambert-W centering, the joint distribution functions of the slowest observations and of the
logarithmic Poisson arrival times, and convergence in distribution from distribution functions.
-/

@[expose] public section

namespace WantedExt.Biology.SlowestFirstPassageWanted

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators

-- The statement is kept verbatim from its wanted form: the proof does not need `hpos`, and the
-- binder name `htail` is part of the statement.
set_option linter.unusedVariables false in
/-- **Gumbel-type limits of the slowest first-passage times.**
The `τ i` are independent copies of a measurable, almost surely positive, finite real
first-passage time. Its survival function has tail
`S(t) ~ A (λt)^(-p) exp (-λt)`, with `A > 0`, `λ > 0`, and arbitrary real `p`.
The exact binomial order-statistic law holds for every `k < N` and real threshold.
For every `b` with `b N - referenceCenter A p N → 0`, the centered order statistics
converge to `logArrival E k` for independent measurable unit-rate exponentials `E`.
Its CDF is `Γ(k+1, exp(-y))/k!`, where the upper incomplete gamma is written as
`∫ u in Ici (exp (-y)), u^k exp(-u)`. At `k = 0` this is the standard Gumbel CDF.
The joint vector is ordered from the `(k+1)`-st slowest to the slowest, and uses the
same exponential sequence for all its coordinates.

The lower-branch argument is in `(-exp (-1), 0)` eventually when `p < 0`.
Both `log(AN) - p log(log(AN))` (on the eventual domain `AN > e`) and the
absolute-value correction to the source's logarithmic centering are admissible.
Every admissible centering satisfies `AN b_N^(-p) exp(-b_N) → 1`.
The finite-real and measurability assumptions specify the random variables in the source.
The Poisson asymptotic prerequisite is
`Cslib.Bioinformatics.Alignment.ScoreSignificance.TwoSequence.tendsto_elemSymm`.

Source: S. D. Lawley and J. Johnson, "Slowest first passage times, redundancy, and
menopause timing", Journal of Mathematical Biology (2023),
https://doi.org/10.1007/s00285-023-01921-9; arXiv:2206.09255v2,
Theorem 1, Corollary 3, and equations (6), (10)–(11)
(journal version: Theorem 1 and Corollary 1).
Equation (11) is read with absolute values for negative `p`. -/
theorem slowest_firstPassage_limits
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (τ : ℕ → Ω → ℝ) (hτ : ∀ i, Measurable (τ i))
    (hindep : iIndepFun τ P) (hident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 < τ 0 ω)
    (E : ℕ → Ω' → ℝ) (hE : ∀ i, Measurable (E i))
    (hEindep : iIndepFun E Q) (hElaw : ∀ i, HasLaw (E i) (expMeasure 1) Q)
    (A rate p : ℝ) (hA : 0 < A) (hRate : 0 < rate) :
    let S := fun t : ℝ => (P {ω | t < τ 0 ω}).toReal
    (∀ N k : ℕ, k < N → ∀ t : ℝ,
      (P {ω | slowestOrderStatistic τ k N ω ≤ t}).toReal =
        ∑ i ∈ Finset.range (k + 1),
          (N.choose i : ℝ) * (1 - S t) ^ (N - i) * S t ^ i) ∧
    (∀ (htail : Asymptotics.IsEquivalent atTop S
      (fun t : ℝ => A * (rate * t) ^ (-p) * exp (-rate * t))),
    (p < 0 → ∀ᶠ N : ℕ in atTop,
      -exp (-1) < (A * N) ^ (1 / p) / p ∧ (A * N) ^ (1 / p) / p < 0) ∧
    (∀ᶠ N : ℕ in atTop, exp 1 < A * N) ∧
    Tendsto (fun N : ℕ => log (A * N) - p * log (log (A * N)) -
      referenceCenter A p N) atTop (𝓝 0) ∧
    (p ≠ 0 → Tendsto (fun N : ℕ => log (A * N) -
      p * log (abs (log (abs ((A * N) ^ (1 / p) / p)))) - p * log (abs p) -
        referenceCenter A p N) atTop (𝓝 0)) ∧
    (∀ b : ℕ → ℝ,
      Tendsto (fun N => b N - referenceCenter A p N) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => A * N * (b N) ^ (-p) * exp (-b N)) atTop (𝓝 1) ∧
      (∀ k : ℕ,
        TendstoInDistribution (fun N ω => rate * slowestOrderStatistic τ k N ω - b N)
          atTop (logArrival E k) (fun _ => P) Q ∧
        (∀ y : ℝ, (Q {ω | logArrival E k ω ≤ y}).toReal =
          (∫ u in Set.Ici (exp (-y)), u ^ k * exp (-u)) / (k.factorial : ℝ)) ∧
        (∀ y : ℝ, Tendsto
          (fun N => (P {ω | rate * slowestOrderStatistic τ k N ω - b N ≤ y}).toReal)
          atTop (𝓝 ((∫ u in Set.Ici (exp (-y)), u ^ k * exp (-u)) /
            (k.factorial : ℝ)))) ∧
        TendstoInDistribution
          (fun N ω => fun j : Fin (k + 1) =>
            rate * slowestOrderStatistic τ (k - j.val) N ω - b N)
          atTop (fun ω => fun j : Fin (k + 1) => logArrival E (k - j.val) ω)
          (fun _ => P) Q)) ∧
    (∀ y : ℝ, (Q {ω | logArrival E 0 ω ≤ y}).toReal = gumbelCDF 0 1 y)) := by
  intro S
  have hS : ∀ t, S t = (P {ω | t < τ 0 ω}).toReal := fun t => rfl
  refine ⟨fun N k hk t => slowestOrderStatistic_cdf P τ hτ hindep hident hk t, ?_⟩
  intro htail
  -- the joint convergence in distribution, for every `k`, and an admissible centering `b`
  have hjoint : ∀ b : ℕ → ℝ, Tendsto (fun N => b N - referenceCenter A p N) atTop (𝓝 0) →
      ∀ k : ℕ, TendstoInDistribution
        (fun N ω => fun j : Fin (k + 1) =>
          rate * slowestOrderStatistic τ (k - j.val) N ω - b N)
        atTop (fun ω => fun j : Fin (k + 1) => logArrival E (k - j.val) ω)
        (fun _ => P) Q := by
    intro b hb k
    refine tendstoInDistribution_of_tendsto_cdf_pi P Q _ _
      (fun N => Measurable.of_eval fun j =>
        ((measurable_slowestOrderStatistic hτ _ N).const_mul rate).sub_const _)
      (Measurable.of_eval fun j => measurable_logArrival hE _) ?_
    intro y
    have hset : ∀ N : ℕ, {ω | ∀ j : Fin (k + 1),
        rate * slowestOrderStatistic τ (k - j.val) N ω - b N ≤ y j} =
        {ω | ∀ m : Fin (k + 1), slowestOrderStatistic τ m N ω ≤
          (y (Fin.rev m) + b N) / rate} := by
      intro N
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h m
        have := h (Fin.rev m)
        rw [Fin.val_rev, show k - (k + 1 - ((m : ℕ) + 1)) = m by omega] at this
        rw [le_div_iff₀ hRate]
        linarith
      · intro h j
        have := h (Fin.rev j)
        rw [Fin.val_rev, show k + 1 - ((j : ℕ) + 1) = k - j by omega, le_div_iff₀ hRate,
          Fin.rev_rev] at this
        linarith
    have hlimset : {ω | ∀ j : Fin (k + 1), logArrival E (k - j.val) ω ≤ y j} =
        {ω | ∀ m : Fin (k + 1), logArrival E m ω ≤ y (Fin.rev m)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h m
        have := h (Fin.rev m)
        rwa [Fin.val_rev, show k - (k + 1 - ((m : ℕ) + 1)) = m by omega] at this
      · intro h j
        have := h (Fin.rev j)
        rwa [Fin.val_rev, show k + 1 - ((j : ℕ) + 1) = k - j by omega, Fin.rev_rev] at this
    simp_rw [hset, hlimset]
    rw [logArrival_joint_cdf Q E hEindep hElaw k (fun m => y (Fin.rev m))]
    refine tendsto_joint_cdf P τ hτ hindep hident k (fun N m => (y (Fin.rev m) + b N) / rate)
      (fun m => exp (-y (Fin.rev m))) fun m => ?_
    exact tendsto_mul_survival A rate p hA hRate S htail b hb (y (Fin.rev m))
  refine ⟨fun hp => lowerArg_eventually A p hA hp, exp_one_lt_eventually A hA,
    tendsto_logCenter_sub_referenceCenter A p hA,
    fun hp => tendsto_absCenter_sub_referenceCenter A p hA hp, ?_,
    fun y => logArrival_zero_cdf Q E hEindep hElaw y⟩
  intro b hb
  refine ⟨tendsto_admissible A p hA b hb, fun k => ?_⟩
  have hJ := hjoint b hb k
  have hU : TendstoInDistribution (fun N ω => rate * slowestOrderStatistic τ k N ω - b N)
      atTop (logArrival E k) (fun _ => P) Q := by
    have h0 := hJ.continuous_comp (g := fun v : Fin (k + 1) → ℝ => v 0) (continuous_apply 0)
    simpa [Function.comp_def] using h0
  refine ⟨hU, fun y => logArrival_cdf Q E hEindep hElaw k y, fun y => ?_, hJ⟩
  rw [← logArrival_cdf Q E hEindep hElaw k y]
  exact tendsto_cdf_of_tendstoInDistribution P Q _ _ hU y
    (logArrival_atom Q E hEindep hElaw k y)

end WantedExt.Biology.SlowestFirstPassageWanted
