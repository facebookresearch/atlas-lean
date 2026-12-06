/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathBirths
public import MathlibExt.Probability.Distributions.BernoulliTrialsSuccess

/-!
# Probability of acquiring resistance in a growing drug-tolerant population

Hata et al. (2016, Online Methods) model the lung cancer cells that tolerate an EGFR inhibitor
by a branching process: from `N₀` drug-tolerant cells at time `0`, each cell divides at rate `b`
and dies at rate `d`, with `b > d ≥ 0`; at each birth the daughter acquires a given resistance
mutation (EGFR T790M) with probability `μ`, independently of everything else, and a mutant
daughter becomes a resistant cell, with rates of its own, outside the drug-tolerant population.
This population can be built from the linear birth–death population of rates `b` and `d` in which
no daughter is removed, of mean size `N₀ e^{(b-d)t}`
(`MathlibExt.Probability.LinearBirthDeath.hasSum_mul_transitionProb`): mark each of its births
independently with probability `μ`, and remove each marked daughter together with its
descendants. The two populations coincide up to the first marked birth, so the mutation has
arisen by time `T` exactly when one of the first `K` births of the population without removals
is marked, `K` being its number of births on `[0, T]`. The expected number of these births is
taken to be `B(T) = ∫₀ᵀ b N₀ e^{(b-d)t} dt = b N₀ (e^{(b-d)T} - 1) / (b - d)`
(`MathlibExt.Probability.LinearBirthDeath.expectedBirths`, with
`MathlibExt.Probability.LinearBirthDeath.expectedBirths_eq_integral` and
`MathlibExt.Probability.LinearBirthDeath.expectedBirths_eq_of_ne`). Fixing the number of births at
this mean gives the acquisition probability `R(T) = 1 - (1 - μ)^{B(T)}` (`acquisitionProb`);
Hata et al. fix it at the large-time form `b N₀ e^{(b-d)T} / (b - d)` of `B(T)`.

`acquisitionProb_spec` states, with `B = B(T)` and `R = R(T)`: the integral and closed forms of
`B`; that `B` is its large-time form less the fraction `e^{-(b-d)T}` of it; the bounds
`μ B / (1 + μ B) ≤ R ≤ μ B / (1 - μ)`, and `R ≤ μ B` when `B ≥ 1` (Bernoulli's inequality), which
compare `R` with `μ B`; and, for every random number `K` of births with mean `B` and mutations
independent of each other and of `K`, that some daughter of the first `K` births carries the
mutation with probability `1 - E[(1 - μ)^K]`, so that this probability, and that of every event
that needs such a daughter, such as the establishment of a resistant lineage founded by time `T`,
is at most `R` (Jensen's inequality).

Conventions: `μ` is a probability per birth (per cell division), not a rate per unit time, and not
the population-genetic `θ = 4Nu` of the Biology conventions; time is in the units of the rates `b`
and `d` (hours in the source).

## Main definitions

* `acquisitionProb b d μ T N₀`: `R(T) = 1 - (1 - μ)^{B(T)}`.

## Main results

* `acquisitionProb_spec`: the integral, closed and large-time forms of `B(T)`, the bounds on
  `R(T)` in terms of `μ B(T)`, and the bound `R(T)` on the probability of acquiring the mutation
  by time `T` for every random number of births with mean `B(T)`.

## References

* A. N. Hata, M. J. Niederst, H. L. Archibald et al., *Tumor cells can follow distinct
  evolutionary paths to become resistant to epidermal growth factor receptor inhibition*,
  Nat. Med. 22 (2016), 262–269, <https://doi.org/10.1038/nm.4040>, Online Methods ("Mathematical
  modeling of evolution of T790M from drug tolerant cells").
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability MathlibExt.Probability.LinearBirthDeath

namespace Domains.Biology.CancerGenomics.AcquiredResistance

universe u

/-- **Probability of acquiring resistance by time `T`.** For a drug-tolerant population of `N₀`
cells at time `0`, whose cells divide at rate `b` and die at rate `d`, and in which the daughter of
each birth acquires a given resistance mutation with probability `μ`, `acquisitionProb b d μ T N₀`
is `R(T) = 1 - (1 - μ)^{B(T)}`, where `B(T)` is the expected number of births on `[0, T]` as
`MathlibExt.Probability.LinearBirthDeath.expectedBirths b d T N₀` defines it: the integral over
`[0, T]` of `b` times the mean size, which is `∫₀ᵀ b N₀ e^{(b-d)t} dt` for `0 ≤ b`, `0 ≤ d` and
`0 ≤ T` (`MathlibExt.Probability.LinearBirthDeath.expectedBirths_eq_integral`). Among `n` births
whose daughters mutate independently with probability `μ`, some daughter mutates with probability
`1 - (1 - μ)^n` (`MathlibExt.Probability.measureReal_exists_lt_eq_one_sub_pow`), and `R(T)` puts
`B(T)` in place of `n`. Meaningful for `0 ≤ μ ≤ 1`, `0 ≤ b`, `0 ≤ d` and `0 ≤ T`.

Source: A. N. Hata, M. J. Niederst, H. L. Archibald et al., Nat. Med. 22 (2016), 262–269, Online
Methods, where `b N₀ e^{(b-d)T} / (b - d)`, the large-time form of `B(T)`, takes the place of
`n`. -/
noncomputable def acquisitionProb (b d μ T : ℝ) (N₀ : ℕ) : ℝ :=
  1 - (1 - μ) ^ expectedBirths b d T N₀

/-- **Probability of acquiring resistance in a growing drug-tolerant population.** Let
`0 ≤ d < b` be the death and birth rates of the cells of a drug-tolerant population of `N₀` cells
at time `0`, let `0 < μ < 1` be the probability that the daughter of a birth acquires a given
resistance mutation, and let `T ≥ 0`. Write `B = B(T)` for the expected number of births on
`[0, T]` as `MathlibExt.Probability.LinearBirthDeath.expectedBirths b d T N₀` defines it, the
integral over `[0, T]` of `b` times the mean size of the linear birth–death population, and
`R = R(T) = 1 - (1 - μ)^B` (`acquisitionProb b d μ T N₀`). Then:

1. `B = ∫₀ᵀ b N₀ e^{(b-d)t} dt = b N₀ (e^{(b-d)T} - 1) / (b - d)`;
2. `B = (b N₀ e^{(b-d)T} / (b - d)) (1 - e^{-(b-d)T})`: `B` is its large-time form
   `b N₀ e^{(b-d)T} / (b - d)` less the fraction `e^{-(b-d)T}` of it;
3. `μ B / (1 + μ B) ≤ R ≤ μ B / (1 - μ)`;
4. if `B ≥ 1`, then `R ≤ μ B`;
5. let `P` be a probability measure on a measurable space `Ω`, let `K : Ω → ℕ` be measurable with
   finite mean `E[K] = B`, and let `ξ i : Ω → Bool`, for `i : ℕ`, be measurable, independent,
   each `true` with probability `μ`, and jointly independent of `K`. (In the model, `K` is the
   number of births on `[0, T]` of the linear birth–death population of rates `b` and `d` in
   which no mutant daughter is removed, which coincides with the drug-tolerant population up to
   the first mutation, and `ξ i` says that the daughter of its `i`-th birth carries the mutation.)
   Then some `i < K` has `ξ i = true` with probability `1 - G_K(1 - μ)`, where `G_K(s) = E[s^K]`
   is the probability generating function of `K` (`MathlibExt.Probability.pgf`), and every event
   contained in that one, such as the establishment of a resistant lineage founded by time `T`,
   has probability at most `R`.

Source: A. N. Hata, M. J. Niederst, H. L. Archibald et al., Nat. Med. 22 (2016), 262–269, Online
Methods: the model, the count `b N₀ e^{(b-d)T} / (b - d)` of births on `[0, T]`, and the
approximation of `1 - (1 - μ)^{b N₀ e^{(b-d)T} / (b - d)}` by `μ b N₀ e^{(b-d)T} / (b - d)`. -/
theorem acquisitionProb_spec {b d μ T : ℝ} (N₀ : ℕ) (hd : 0 ≤ d) (hdb : d < b) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hT : 0 ≤ T) :
    expectedBirths b d T N₀ = ∫ t in (0 : ℝ)..T, b * (N₀ * exp ((b - d) * t)) ∧
    expectedBirths b d T N₀ = b * N₀ * (exp ((b - d) * T) - 1) / (b - d) ∧
    expectedBirths b d T N₀ =
      b * N₀ * exp ((b - d) * T) / (b - d) * (1 - exp (-((b - d) * T))) ∧
    μ * expectedBirths b d T N₀ / (1 + μ * expectedBirths b d T N₀) ≤
      acquisitionProb b d μ T N₀ ∧
    acquisitionProb b d μ T N₀ ≤ μ * expectedBirths b d T N₀ / (1 - μ) ∧
    (1 ≤ expectedBirths b d T N₀ → acquisitionProb b d μ T N₀ ≤ μ * expectedBirths b d T N₀) ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → ℕ)
      (ξ : ℕ → Ω → Bool), Measurable K → (∀ i, Measurable (ξ i)) → iIndepFun ξ P →
      (∀ i, P.real {ω | ξ i ω = true} = μ) → IndepFun K (fun ω i ↦ ξ i ω) P →
      Integrable (fun ω ↦ (K ω : ℝ)) P → ∫ ω, (K ω : ℝ) ∂P = expectedBirths b d T N₀ →
      P.real {ω | ∃ i < K ω, ξ i ω = true} = 1 - pgf K P (1 - μ) ∧
      ∀ E ⊆ {ω | ∃ i < K ω, ξ i ω = true}, P.real E ≤ acquisitionProb b d μ T N₀ := by
  have hb : 0 < b := hd.trans_lt hdb
  have hc : 0 < b - d := sub_pos.2 hdb
  have hB := expectedBirths_eq_of_ne hb.le hd hT hdb.ne' N₀
  -- the expected number of births is nonnegative
  have hB0 : 0 ≤ expectedBirths b d T N₀ := by
    rw [hB]
    have : 1 ≤ exp ((b - d) * T) := one_le_exp (mul_nonneg hc.le hT)
    have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
    exact div_nonneg (mul_nonneg (mul_nonneg hb.le this) (by linarith)) hc.le
  have hupper : acquisitionProb b d μ T N₀ ≤ μ * expectedBirths b d T N₀ / (1 - μ) :=
    one_sub_rpow_le_mul_div hμ1 hB0
  refine ⟨expectedBirths_eq_integral hb.le hd hT N₀, hB,
    expectedBirths_eq_mul_one_sub hb.le hd hT hdb.ne' N₀,
    div_one_add_le_one_sub_rpow hμ0.le hμ1.le hB0, hupper, fun h1 ↦ ?_, ?_⟩
  · -- Bernoulli's inequality `1 - B μ ≤ (1 - μ)^B` for `B ≥ 1`
    have h := one_add_mul_self_le_rpow_one_add (s := -μ) (by linarith) h1
    rw [← sub_eq_add_neg] at h
    rw [acquisitionProb]
    linarith
  · intro Ω _ P _ K ξ hK hξ hind hp hKξ hint hmean
    refine ⟨measureReal_exists_lt_eq_one_sub_pgf hK hξ hind hp hKξ, fun E hE ↦ ?_⟩
    calc P.real E ≤ P.real {ω | ∃ i < K ω, ξ i ω = true} := measureReal_mono hE
      _ ≤ 1 - (1 - μ) ^ (∫ ω, (K ω : ℝ) ∂P) :=
        measureReal_exists_lt_le_one_sub_rpow hK hξ hind hp hKξ hint hμ1
      _ = acquisitionProb b d μ T N₀ := by rw [hmean, acquisitionProb]

end Domains.Biology.CancerGenomics.AcquiredResistance
