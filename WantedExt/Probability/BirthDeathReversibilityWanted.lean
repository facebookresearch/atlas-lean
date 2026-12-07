/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.Instances.Nat

/-! # Reversibility of stationary birth–death processes -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace WantedExt.Probability

/-- A stationary, time-homogeneous, irreducible birth–death process on `{0, …, K}`
for a positive integer `K`, or on all of `ℕ`, is reversible: every finite vector of
observations at real times has the same law after reflection about any real time.
The observation times may be unordered or repeated.

The Markov property conditions on the natural filtration of the entire past;
`P h` is the transition kernel for the nonnegative elapsed time `h`. Rates use
the usual right-hand limit as elapsed time decreases to zero. Almost every path
is constant on a positive right interval at each time, and has only finitely many
discontinuities on every bounded interval. These encode positive holding times
and non-explosion with the usual right-continuous convention at jumps.
Coordinate measurability is explicit; on this countable discrete state space,
strong measurability is equivalent to measurability.

Sources: F. P. Kelly, *Reversibility and Stochastic Networks* (Wiley, 1979),
Chapter 1, §1.1, pp. 1–3; §1.2, p. 5, Theorem 1.3 and (1.6), pp. 6–7,
Lemma 1.5, p. 9; §1.3, pp. 10–11,
https://www.statslab.cam.ac.uk/~frank/BOOKS/kelly_book.html.
R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed.
(Springer, 2008), §7.5, pp. 271–273, (7.29)–(7.30),
https://doi.org/10.1007/978-0-387-78168-6. -/
theorem_wanted stationary_birth_death_reversible
    (S : Set ℕ)
    (state_space : S = Set.univ ∨ ∃ K : ℕ, 0 < K ∧ S = Set.Iic K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → S) (measurable : ∀ t, StronglyMeasurable (X t))
    (P : ℝ≥0 → Kernel S S) [∀ h, IsMarkovKernel (P h)]
    (markov : ∀ (t : ℝ) (h : ℝ≥0) (k : S),
      μ[fun ω => if X (t + h) ω = k then (1 : ℝ) else 0 |
        Filtration.natural X measurable t] =ᵐ[μ]
        fun ω => (P h (X t ω) {k}).toReal)
    (irreducible : ∀ j k : S, ∃ h : ℝ≥0, 0 < h ∧ 0 < P h j {k})
    (holding : ∀ᵐ ω ∂μ, ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧
      ∀ u ∈ Set.Ico t (t + ε), X u ω = X t ω)
    (nonexplosive : ∀ᵐ ω ∂μ, ∀ a b : ℝ,
      {t : ℝ | t ∈ Set.Icc a b ∧ ¬ ContinuousAt (fun u => X u ω) t}.Finite)
    (q : S → S → ℝ)
    (rates : ∀ j k : S, j ≠ k →
      Tendsto (fun h : ℝ => (P h.toNNReal j {k}).toReal / h)
        (𝓝[>] 0) (𝓝 (q j k)))
    (birth_death : ∀ j k : S, j ≠ k →
      (j : ℕ) + 1 ≠ (k : ℕ) → (k : ℕ) + 1 ≠ (j : ℕ) → q j k = 0)
    (stationary : ∀ (n : ℕ) (times : Fin n → ℝ) (h : ℝ),
      IdentDistrib (fun ω i => X (times i) ω)
        (fun ω i => X (times i + h) ω) μ μ) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (times : Fin n → ℝ) (τ : ℝ),
      IdentDistrib (fun ω i => X (times i) ω)
        (fun ω i => X (τ - times i) ω) μ μ

end WantedExt.Probability
