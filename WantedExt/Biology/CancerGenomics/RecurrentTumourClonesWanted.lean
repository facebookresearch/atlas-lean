/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.RecurrentTumourClones

/-!
# Limit theorems at the recurrence of a resistant tumour

In the recurrence model of `Domains.Biology.CancerGenomics.RecurrentTumourClones`, a tumour of
`n` drug-sensitive cells (a birth–death process with birth rate `r₀ ≥ 0`, death rate `d₀` and
net rate `λ₀ = r₀ - d₀ < 0`) produces resistant mutants at rate `n^(-α)` per sensitive cell, for
`0 < α < 1`, and each mutant founds a clone, a birth–death process with birth rate `r₁`, death
rate `d₁ ≥ 0` and net rate `λ₁ = r₁ - d₁ > 0`. The statement here collects the mean of the
resistant population, the logarithmic order of the deterministic recurrence scale `ζ_n`, and the
concentration at polynomial rates of the recurrence time `γ_n`, of the clone numbers `I_n(γ_n)`
and `Î_n(γ_n)`, and of the Simpson index `R_n(γ_n)`. The logarithmic order of `ζ_n` is also
proved, as `tendsto_recurrenceScale_div_log`.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.RecurrentTumourClonesWanted

open MeasureTheory Filter Topology
open Domains.Biology.CancerGenomics.RecurrentTumourClones

open scoped ENNReal

/-- **Clone number and Simpson index at tumour recurrence.** Let the birth and death rates
satisfy `r₀ ≥ 0`, `d₁ ≥ 0`, `λ₀ = r₀ - d₀ < 0` and `λ₁ = r₁ - d₁ > 0`, and let `0 < α < 1`.
Under `noiseLaw`:

1. the resistant population has mean `E[Z₁ⁿ(t)] = Φ₁ⁿ(t)` for every `n` and every `t ≥ 0`,
   where `Φ₁ⁿ(t) = n^(1-α) e^(λ₁ t) (1 - e^((λ₀-λ₁) t)) / (λ₁ - λ₀)` (`meanResistant`);
2. the solution `ζ_n` of `Φ₁ⁿ(t) = n` (`recurrenceScale`) satisfies `ζ_n ∼ (α / λ₁) log n`;
3. for every `ε > 0` and `u < (1 - α) / 2`, `P(n^u |γ_n - ζ_n| > ε) → 0`;
4. for every `ε > 0` and `u < min ((1 - α) / 2) (-λ₀ α / (2 λ₁))`,
   `P(n^u |I_n(γ_n) / n^(1-α) + λ₁ / (λ₀ r₁)| > ε) → 0`;
5. for every `ε > 0` and `u < min ((1 - α) / 2) (min (-λ₀ α / (2 λ₁)) α)`, the same holds for
   the number `Î_n(γ_n)` of clones alive at `γ_n`;
6. for every `ε > 0` and `u < min (α / 4) ((1 - α) / 4)`,
   `P(n^u |n^(1-α) R_n(γ_n) - 2 r₁ (λ₁ - λ₀)² / (λ₁ (2 λ₁ - λ₀))| > ε) → 0`.

In items 3 to 6 the source's recurrence time is infinite when the resistant population never
reaches `n`, so each deviation event includes that event (`¬ Recurs`).

Source: K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient,
single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5)
(2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1:
Section 2.1 and Eq. (2.1) with `β = 1` (model and recurrence time), Section 2.2 and Eq. (2.2)
(clone numbers and Simpson index), Section 2.3 and Eq. (2.3) (`Φ₁ⁿ`, `ζ_n`), Theorem 1 and
Eq. (3.1) (item 3), Theorem 2 and Eq. (3.2) (item 4), Corollary 1, Eq. (3.3) and Proposition 1
(item 5), Theorem 3, Eq. (3.6) and Lemma 5 of Section 6.4 (item 6). -/
public theorem_wanted cloneNumber_simpson_at_recurrence (P : Params) (hr₀ : 0 ≤ P.r₀)
    (hd₁ : 0 ≤ P.d₁) (h₀ : P.netRate₀ < 0) (h₁ : 0 < P.netRate₁) (hα₀ : 0 < P.α)
    (hα₁ : P.α < 1) :
    (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, (resistantSize P n t ω : ℝ≥0∞) ∂noiseLaw = ENNReal.ofReal (meanResistant P n t)) ∧
    Tendsto (fun n : ℕ => recurrenceScale P n / (P.α / P.netRate₁ * Real.log n)) atTop
      (𝓝 1) ∧
    (∀ ε > 0, ∀ u < (1 - P.α) / 2,
      Tendsto (fun n : ℕ => noiseLaw {ω | ¬ Recurs P n ω ∨
        ε < (n : ℝ) ^ u * |recurrenceTime P n ω - recurrenceScale P n|}) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ u < min ((1 - P.α) / 2) (-P.netRate₀ * P.α / (2 * P.netRate₁)),
      Tendsto (fun n : ℕ => noiseLaw {ω | ¬ Recurs P n ω ∨
        ε < (n : ℝ) ^ u * |(cloneCount P n (recurrenceTime P n ω) ω : ℝ) /
          (n : ℝ) ^ (1 - P.α) - cloneNumberLimit P|}) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ u < min ((1 - P.α) / 2) (min (-P.netRate₀ * P.α / (2 * P.netRate₁)) P.α),
      Tendsto (fun n : ℕ => noiseLaw {ω | ¬ Recurs P n ω ∨
        ε < (n : ℝ) ^ u * |(aliveCloneCount P n (recurrenceTime P n ω) ω : ℝ) /
          (n : ℝ) ^ (1 - P.α) - cloneNumberLimit P|}) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ u < min (P.α / 4) ((1 - P.α) / 4),
      Tendsto (fun n : ℕ => noiseLaw {ω | ¬ Recurs P n ω ∨
        ε < (n : ℝ) ^ u * |(n : ℝ) ^ (1 - P.α) * simpsonAt P n (recurrenceTime P n ω) ω -
          simpsonLimit P|}) atTop (𝓝 0))

end WantedExt.Biology.CancerGenomics.RecurrentTumourClonesWanted
