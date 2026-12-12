/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.TournamentRatchetExtinction
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Asymptotic targets for the finite tournament ratchet -/

@[expose] public section

open Filter Topology Asymptotics

namespace TournamentRatchet

/-- For `m → 0`, `Nm → ∞`, eventually positive `m` and `ρ₀ ≤ ρ < 1` for some fixed
`0 < ρ₀ < 1`, assume `Nm(1−ρ)² → 0`. From counts `1 ≤ j ≤ N` eventually satisfying
`j ≪ √((N/m)/log(N/m))`, the mean time to zero is equivalent to
`2j (log √(N/m) − log j)`; `≪` means that the ratio tends to zero.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
Theorem 3.4(a), (3.10)–(3.11), proof in §4.3.1. -/
theorem_wanted polynomial_small_start (m ρ : ℕ → ℝ) (j : ℕ → ℕ)
    (hpar : ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N in atTop, 0 < m N ∧ ρ N ∈ Set.Ico r 1)
    (hm : Tendsto m atTop (𝓝 0)) (hNm : Tendsto (fun N => N * m N) atTop atTop)
    (hpoly : Tendsto (fun N => N * m N * (1 - ρ N) ^ 2) atTop (𝓝 0))
    (hj : ∀ᶠ N in atTop, 1 ≤ j N ∧ j N ≤ N)
    (hsmall : (fun N => (j N : ℝ)) =o[atTop]
      (fun N => Real.sqrt ((N / m N) / Real.log (N / m N)))) :
    (fun N => meanExtinctionTime N (m N) (ρ N) (j N)) ~[atTop]
      (fun N => 2 * (j N : ℝ) * (Real.log (Real.sqrt (N / m N)) - Real.log (j N)))

/-- For `m → 0`, `Nm → ∞`, eventually positive `m` and `ρ₀ ≤ ρ < 1` for some fixed
`0 < ρ₀ < 1`, suppose `Nm(1−ρ)² → 0`. For initial counts eventually in `1,…,N` with
`√(N/m) ≪ j`, the mean extinction time is equivalent to `(π√π/2)√(N/m)`.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
Theorem 3.4(a), (3.12), proof in §4.3.2. -/
theorem_wanted polynomial_large_start (m ρ : ℕ → ℝ) (j : ℕ → ℕ)
    (hpar : ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N in atTop, 0 < m N ∧ ρ N ∈ Set.Ico r 1)
    (hm : Tendsto m atTop (𝓝 0)) (hNm : Tendsto (fun N => N * m N) atTop atTop)
    (hpoly : Tendsto (fun N => N * m N * (1 - ρ N) ^ 2) atTop (𝓝 0))
    (hj : ∀ᶠ N in atTop, 1 ≤ j N ∧ j N ≤ N)
    (hlarge : (fun N => Real.sqrt (N / m N)) =o[atTop] (fun N => (j N : ℝ))) :
    (fun N => meanExtinctionTime N (m N) (ρ N) (j N)) ~[atTop]
      (fun N => (Real.pi * Real.sqrt Real.pi / 2) * Real.sqrt (N / m N))

/-- For `m → 0`, `Nm → ∞`, eventually positive `m` and `ρ₀ ≤ ρ < 1` for some fixed
`0 < ρ₀ < 1`, assume `Nm(1−ρ)² → ∞`. For initial counts eventually in `1,…,N` with
`1/(m(1−ρ)) ≪ j`, the mean extinction time is equivalent to `vₙ√(π/(mN))/(1−ρ)`.
This is the large-start case, not the assertion for every diverging initial count.
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
Theorem 3.4(b), (3.14)–(3.16), first case. -/
theorem_wanted exponential_large_start (m ρ : ℕ → ℝ) (j : ℕ → ℕ)
    (hpar : ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N in atTop, 0 < m N ∧ ρ N ∈ Set.Ico r 1)
    (hm : Tendsto m atTop (𝓝 0)) (hNm : Tendsto (fun N => N * m N) atTop atTop)
    (hexp : Tendsto (fun N => N * m N * (1 - ρ N) ^ 2) atTop atTop)
    (hj : ∀ᶠ N in atTop, 1 ≤ j N ∧ j N ≤ N)
    (hlarge : (fun N => 1 / (m N * (1 - ρ N))) =o[atTop] (fun N => (j N : ℝ))) :
    (fun N => meanExtinctionTime N (m N) (ρ N) (j N)) ~[atTop]
      (fun N => Real.sqrt (Real.pi / (m N * N)) / (1 - ρ N) * visitScale N (m N) (ρ N))

/-- For `m → 0`, `Nm → ∞`, eventually positive `m` and `ρ₀ ≤ ρ < 1` for some fixed
`0 < ρ₀ < 1`, assume `Nm(1−ρ)² → ∞`. Starting strictly above `a = (1−ρ)N` at `j ≤ N`,
the expected number of visits to `⌊a⌋` is equivalent to `vₙ` from (3.14).
Sources: Igelbrink, González Casanova, Smadi and Wakolbinger, arXiv:2306.00471v3,
Theorem 3.4(b), last paragraph; §4.4, (4.28)–(4.30). -/
theorem_wanted exponential_visits (m ρ : ℕ → ℝ) (j : ℕ → ℕ)
    (hpar : ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ N in atTop, 0 < m N ∧ ρ N ∈ Set.Ico r 1)
    (hm : Tendsto m atTop (𝓝 0)) (hNm : Tendsto (fun N => N * m N) atTop atTop)
    (hexp : Tendsto (fun N => N * m N * (1 - ρ N) ^ 2) atTop atTop)
    (hj : ∀ᶠ N in atTop, (1 - ρ N) * N < (j N : ℝ) ∧ j N ≤ N) :
    (fun N => meanVisits N (m N) (ρ N) (j N) ⌊(1 - ρ N) * N⌋₊) ~[atTop]
      (fun N => visitScale N (m N) (ρ N))

end TournamentRatchet
