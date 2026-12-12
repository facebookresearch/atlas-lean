/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.Superspreading
public import MathlibExt.Probability.BranchingProcess.TotalProgeny
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.ENat.Basic

/-!
# Outbreak size distribution under negative-binomial offspring

A single imported case starts a Galton–Watson branching process in which every case independently
causes a negative-binomial number of secondary cases with mean `R₀ > 0` and dispersion `k > 0`
(`nbOffspring R₀ k`). Let `J ≥ 1` be the total number of cases ever caused by the introduction,
including the index case. In the statement, the offspring numbers `ξ₀, ξ₁, …` are independent
random variables on a probability space, each with law `nbOffspring R₀ k`, and `J` is the
extended natural number `X` specified through the exploration of the process: after `n` cases have
been processed the number of cases found and not yet processed is `1 + ξ₀ + ⋯ + ξ_{n-1} - n`;
`X = n` exactly when `n ≥ 1` is the first time this is `0` (`IsFirstPassage`), and `X = ∞` (an
unbounded outbreak) when there is no such `n`.

The formula for `P(J = j)` is the case of one index case of the finite cluster-size formula of
`CensoredClusterLikelihoodWanted`; it is stated here in the notation of the page together with the
parts that page needs beyond it: the total mass of the finite sizes as the extinction probability,
the mean outbreak size, and the probability of an unbounded outbreak.

Sources: the distribution formula for the branching-process model of introductions, N. D.
Grubaugh, J. T. Ladner, M. U. G. Kraemer et al., "Genomic epidemiology reveals multiple
introductions of Zika virus into the United States", Nature (2017), Methods,
<https://doi.org/10.1038/nature22400>; for the supercritical outcome, H. Nishiura, P. Yan,
C. K. Sleeman and C. J. Mode, "Estimating the transmission potential of supercritical processes
based on the final size distribution of minor outbreaks", J. Theor. Biol. 294 (2012), 48–55,
Section 2.2, Equations (2) and (4), <https://doi.org/10.1016/j.jtbi.2011.10.039> (reference 67 of
Grubaugh et al.). The Methods of Grubaugh et al. support only the finite-size formula: they do not
prove the normalisation, the mean or the supercritical outcome stated below.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.NegativeBinomialOutbreakSizeWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.Epidemiology.Superspreading
open MathlibExt.Probability.GaltonWatson (IsFirstPassage extinctionProb)

/-- **The outbreak size distribution under negative-binomial offspring.** Let `R₀, k > 0`, let
`ξ₀, ξ₁, …` be independent with law `nbOffspring R₀ k`, and let `X` be the total progeny as above
(`X = n` iff `n` is the first time the exploration queue empties, `X = ∞` otherwise).

1. For `j ≥ 1`, `P(X = j) = Γ(k j + j - 1) / (Γ(k j) Γ(j + 1)) (R₀ / k)^(j-1) /
   (1 + R₀ / k)^(k j + j - 1)`.
2. The finite outbreak sizes carry total mass equal to the extinction probability of the process:
   `Σ_j P(X = j) = q`, so the missing mass `P(X = ∞) = 1 - q` is the probability of an unbounded
   outbreak.
3. For `R₀ ≤ 1` the outbreak is finite almost surely (the masses sum to one); for `R₀ > 1` an
   unbounded outbreak has positive probability.
4. For `R₀ < 1` the mean outbreak size is `E[X] = Σ_j j P(X = j) = 1 / (1 - R₀)`.

Source: Grubaugh et al. (2017), Methods, for item 1; Nishiura et al. (2012), Section 2.2,
Equations (2) and (4), for the supercritical outcome in item 3. The source of the page does not
prove items 2–4. -/
theorem_wanted negative_binomial_outbreak_size {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {R₀ k : ℝ} (hR : 0 < R₀) (hk : 0 < k)
    (ξ : ℕ → Ω → ℕ) (X : Ω → ℕ∞)
    (hξlaw : ∀ n, HasLaw (ξ n) (nbOffspring R₀ k) P) (hindep : iIndepFun ξ P)
    (hXmeas : AEMeasurable X P)
    (htotal : ∀ᵐ ω ∂P, ∀ n : ℕ,
      X ω = (n : ℕ∞) ↔ (∑ j : Fin n, ξ j ω) + 1 = n ∧ IsFirstPassage 1 n (fun j => ξ j ω)) :
    (∀ j : ℕ, 1 ≤ j →
      P.real {ω | X ω = (j : ℕ∞)} =
        Real.Gamma (k * j + j - 1) / (Real.Gamma (k * j) * Real.Gamma (j + 1)) *
          (R₀ / k) ^ (j - 1) / (1 + R₀ / k) ^ (k * j + j - 1 : ℝ)) ∧
    HasSum (fun j : ℕ => P.real {ω | X ω = ((j + 1 : ℕ) : ℕ∞)})
      (extinctionProb (nbOffspring R₀ k)) ∧
    P.real {ω | X ω = ⊤} = 1 - extinctionProb (nbOffspring R₀ k) ∧
    (R₀ ≤ 1 → P.real {ω | X ω = ⊤} = 0) ∧ (1 < R₀ → 0 < P.real {ω | X ω = ⊤}) ∧
    (R₀ < 1 → HasSum (fun j : ℕ => ((j : ℝ) + 1) * P.real {ω | X ω = ((j + 1 : ℕ) : ℕ∞)})
      (1 / (1 - R₀)))

end WantedExt.Biology.Epidemiology.NegativeBinomialOutbreakSizeWanted
