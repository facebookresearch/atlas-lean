/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Motif-cumulant resumming formula for mean network coherence -/

@[expose] public section

namespace WantedExt.Biology.MotifCumulantResummingWanted

open scoped BigOperators Matrix

/-- The average of all entries, including diagonal entries: `⟨M⟩ = (∑ i, ∑ j, M i j) / N²`.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section III, the mean `⟨·⟩` of Equation (5). -/
noncomputable def meanEntries {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (∑ i, ∑ j, M i j) / (N : ℝ) ^ 2

/-- The motif moment `μ(n, m) = N^(-(n+m+1)) ∑ i, ∑ j, (W₀ⁿ (W₀ᵀ)ᵐ) i j`. For a `0/1`
adjacency matrix with `W₀ i j = 1` for a connection from `j` to `i` (the source's convention), it
is the frequency of `(n, m)` motifs: pairs of directed walks of lengths `n` and `m` from a common
source. For any other real matrix it is the same weighted count. It gives `μ(0, 0) = 1` for a
nonempty network.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section III, after Equation (5). -/
noncomputable def motifMoment {N : ℕ} (W₀ : Matrix (Fin N) (Fin N) ℝ)
    (n m : ℕ) : ℝ :=
  (∑ i, ∑ j, (W₀ ^ n * W₀ᵀ ^ m) i j) / (N : ℝ) ^ (n + m + 1)

/-- `κ` and `κ₂` are the chain and two-branch motif cumulants of `W₀`, where `μ` is
`motifMoment W₀`. For `n ≥ 1`, `μ(n, 0)` is the sum, over the compositions `(n₁, …, n_t)` of
`n`, of `κ(n₁) ⋯ κ(n_t)`. For `n, m ≥ 1`, `μ(n, m)` is the sum, over the compositions
`(n₁, …, n_t)` of `n` and `(m₁, …, m_s)` of `m`, of
`κ(n₂) ⋯ κ(n_t) · (κ₂(n₁, m₁) + κ(n₁) κ(m₁)) · κ(m₂) ⋯ κ(m_s)`.
Only positive lengths occur; a tail with no blocks has product one.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section III, Equations (6)–(7). -/
def IsMotifCumulant {N : ℕ} (W₀ : Matrix (Fin N) (Fin N) ℝ)
    (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ) : Prop :=
  (∀ n : ℕ, motifMoment W₀ (n + 1) 0 =
    ∑ c : Composition (n + 1), (c.blocks.map κ).prod) ∧
  (∀ n m : ℕ, motifMoment W₀ (n + 1) (m + 1) =
    ∑ c : Composition (n + 1), ∑ d : Composition (m + 1),
      let i := c.blocksFun ⟨0, c.length_pos_of_pos (Nat.zero_lt_succ n)⟩
      let j := d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩
      (c.blocks.tail.map κ).prod * (κ₂ i j + κ i * κ j) * (d.blocks.tail.map κ).prod)

/-- At zero frequency, the mean coherence of a finite nonempty homogeneous linear network
with binary adjacency `W₀`, uniform weight `w`, real response `a = Ã(0)`, and positive baseline
spectrum `Sₓ` equals both the motif-moment series and its motif-cumulant resummation.
The covariance resolvent represents independent identically distributed baselines with spectral
matrix `Sₓ I`; the effective coupling is `g = N a w`. Stability uses the complex spectrum of
the real coupling matrix: the spectral radius of `a w W₀` over `ℂ` is less than `1`. The motif
moments are `μ(n, m) = N^(-(n+m+1)) ∑ i, ∑ j, (W₀ⁿ (W₀ᵀ)ᵐ) i j`.

The source's analytic convergence conditions are explicit: the series of `gⁿ κ(n)` over `n ≥ 1`
and of `g^(n+m) κ₂(n, m)` over `n, m ≥ 1` converge absolutely, and the absolute value of the
chain sum (over `n ≥ 1`) is less than one. Network stability makes the moment series converge
absolutely.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section II, Equations (1)–(4);
Section III, Equations (5)–(8) and Theorem III.1; Theorem V.1 for the explicit convergence
conditions; Appendix D for the cumulant recursions.
https://doi.org/10.48550/arXiv.1212.4239. -/
public theorem_wanted meanCoherence_eq_motifCumulantResummation
    (N : ℕ) (hN : 0 < N) (W₀ Sᵧ : Matrix (Fin N) (Fin N) ℝ)
    (a w Sₓ g : ℝ) (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ)
    (hbinary : ∀ i j, W₀ i j = 0 ∨ W₀ i j = 1)
    (hbaseline : 0 < Sₓ) (hg : g = (N : ℝ) * a * w)
    (hstable : spectralRadius ℂ (((a * w) • W₀).map Complex.ofReal) < 1)
    (hcovariance : Sᵧ = (1 - (a * w) • W₀)⁻¹ * (Sₓ • 1) *
      (1 - (a * w) • W₀ᵀ)⁻¹)
    (hcumulants : IsMotifCumulant W₀ κ κ₂)
    (hchain : Summable (fun n : ℕ => g ^ (n + 1) * κ (n + 1)))
    (hbranches : Summable (fun p : ℕ × ℕ =>
      g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1)))
    (hsmall : |∑' n : ℕ, g ^ (n + 1) * κ (n + 1)| < 1) :
    Summable (fun p : ℕ × ℕ => g ^ (p.1 + p.2) * motifMoment W₀ p.1 p.2) ∧
    meanEntries Sᵧ / Sₓ = (1 / (N : ℝ)) *
      (∑' p : ℕ × ℕ, g ^ (p.1 + p.2) * motifMoment W₀ p.1 p.2) ∧
    meanEntries Sᵧ / Sₓ = (1 / (N : ℝ)) *
      ((1 - ∑' n : ℕ, g ^ (n + 1) * κ (n + 1))⁻¹) ^ 2 *
      (1 + ∑' p : ℕ × ℕ, g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1))

end WantedExt.Biology.MotifCumulantResummingWanted
