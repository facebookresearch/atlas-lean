/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.EwensPitman
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Gaussian fluctuations and iterated-logarithm law for Ewens–Pitman block counts

The deferred statement collects Theorems 2.1, 2.3, 2.4, 3.1, 3.3 and 3.4 of B. Bercu and
S. Favaro, *A martingale approach to Gaussian fluctuations and laws of iterated logarithm for
Ewens–Pitman model*, Stochastic Process. Appl. 178 (2024), 104493 (numbered as in
arXiv:2404.07694v2). The urn, the law of its path, the `α`-diversity, the block frequencies and
the centering are in `Domains.Biology.PopulationGenetics.EwensPitman`.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.EwensPitmanWanted

open Domains.Biology.PopulationGenetics.EwensPitman
open MeasureTheory ProbabilityTheory Filter Topology

-- In Lean, division by zero gives `0` and `Real.sqrt` of a negative number is `0`. Along almost
-- every path this affects only finitely many `n` (`K_n ≥ 1` for `n ≥ 1`, `K_{r,n} → ∞`, and
-- `log (log n) > 0` for `n ≥ 3`), and for the convergence in distribution only events whose
-- probability tends to zero, so none of the limits below depends on it. For `n ≥ 3`,
-- `(K_{r,n} - A_{r,n} / b_{r,n}) / √(2 n^α log log n)` is the expression
-- `√(n^α / (2 log log n)) (K_{r,n} / n^α - A_{r,n} / (b_{r,n} n^α))` of Theorem 3.4.
-- The generalized Mittag-Leffler law of Theorem 2.1 is recorded by its moments, which Bercu and
-- Favaro compute in the proof of that theorem. By Stirling's formula the `p`-th moment is at most
-- `C ^ p * Γ(p + 1) ^ (1 - α)` for a constant `C`, so the moments satisfy Carleman's condition
-- and determine the law.

/-- **Gaussian fluctuations and iterated-logarithm law for Ewens–Pitman block counts**
(Bercu and Favaro 2024, Theorems 2.1, 2.3, 2.4, 3.1, 3.3 and 3.4). Let `0 < α < 1` and
`θ > -α`, and let `x` be the path of allelic partitions of the Ewens–Pitman urn (`law`), with
`K_n = (x n).parts.card` blocks after `n` draws, of which `K_{r,n} = (x n).parts.count r` have
size `r`. Then:

1. almost surely `K_n / n^α` converges to the `α`-diversity `S = diversity α x`, and `S > 0`;
   for every `p ∈ ℕ`, `E[S^p] = Γ(θ + 1) Γ(θ / α + p + 1) / (Γ(θ / α + 1) Γ(θ + p α + 1))`, the
   moments of the generalized Mittag-Leffler law (7) of Bercu and Favaro, computed in their
   proof of Theorem 2.1;
2. `(K_n - n^α S) / √K_n` converges in distribution to the standard Gaussian law;
3. almost surely `(K_n - n^α S) / √(2 K_n log log n)` has limit superior `1` and limit
   inferior `-1`;
4. for every `r ≥ 1`: almost surely `K_{r,n} / n^α` converges to `p_α(r) S`, where
   `p_α(r) = blockFreq α r`; `(K_{r,n} - A_{r,n} / b_{r,n}) / √K_{r,n}` converges in
   distribution to the standard Gaussian law, where `A_{r,n} / b_{r,n} = centering α θ r x n`;
   and almost surely `(K_{r,n} - A_{r,n} / b_{r,n}) / √(2 n^α log log n)` has limit superior
   `√(p_α(r) S)` and limit inferior `-√(p_α(r) S)`. -/
theorem_wanted blockCounts_fluctuations_iteratedLog {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hθ : -α < θ) :
    (∀ᵐ x ∂law hα₀.le hα₁ hθ, 0 < diversity α x ∧
      Tendsto (fun n : ℕ ↦ ((x n).parts.card : ℝ) / (n : ℝ) ^ α) atTop
        (𝓝 (diversity α x))) ∧
    (∀ p : ℕ, ∫ x, diversity α x ^ p ∂law hα₀.le hα₁ hθ =
      Real.Gamma (θ + 1) * Real.Gamma (θ / α + p + 1) /
        (Real.Gamma (θ / α + 1) * Real.Gamma (θ + p * α + 1))) ∧
    TendstoInDistribution
      (fun (n : ℕ) (x : (m : ℕ) → m.Partition) ↦
        (((x n).parts.card : ℝ) - (n : ℝ) ^ α * diversity α x) / √((x n).parts.card : ℝ))
      atTop id (fun _ ↦ law hα₀.le hα₁ hθ) (gaussianReal 0 1) ∧
    (∀ᵐ x ∂law hα₀.le hα₁ hθ,
      limsup (fun n : ℕ ↦ (((((x n).parts.card : ℝ) - (n : ℝ) ^ α * diversity α x) /
        √(2 * ((x n).parts.card : ℝ) * Real.log (Real.log n)) : ℝ) : EReal)) atTop = 1 ∧
      liminf (fun n : ℕ ↦ (((((x n).parts.card : ℝ) - (n : ℝ) ^ α * diversity α x) /
        √(2 * ((x n).parts.card : ℝ) * Real.log (Real.log n)) : ℝ) : EReal)) atTop = -1) ∧
    ∀ r : ℕ, 0 < r →
      (∀ᵐ x ∂law hα₀.le hα₁ hθ,
        Tendsto (fun n : ℕ ↦ ((x n).parts.count r : ℝ) / (n : ℝ) ^ α) atTop
          (𝓝 (blockFreq α r * diversity α x))) ∧
      TendstoInDistribution
        (fun (n : ℕ) (x : (m : ℕ) → m.Partition) ↦
          (((x n).parts.count r : ℝ) - centering α θ r x n) / √((x n).parts.count r : ℝ))
        atTop id (fun _ ↦ law hα₀.le hα₁ hθ) (gaussianReal 0 1) ∧
      (∀ᵐ x ∂law hα₀.le hα₁ hθ,
        limsup (fun n : ℕ ↦ (((((x n).parts.count r : ℝ) - centering α θ r x n) /
          √(2 * (n : ℝ) ^ α * Real.log (Real.log n)) : ℝ) : EReal)) atTop =
            ((√(blockFreq α r * diversity α x) : ℝ) : EReal) ∧
        liminf (fun n : ℕ ↦ (((((x n).parts.count r : ℝ) - centering α θ r x n) /
          √(2 * (n : ℝ) ^ α * Real.log (Real.log n)) : ℝ) : EReal)) atTop =
            -((√(blockFreq α r * diversity α x) : ℝ) : EReal))

end WantedExt.Biology.PopulationGenetics.EwensPitmanWanted
