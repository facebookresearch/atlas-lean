/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences

/-!
# Successive step lengths of Cauchy sequences

Repeating a limit point twice before making a small excursion away from it gives a zero
step followed by a positive step. Such excursions can recur indefinitely even as the
sequence converges. Completeness matters for the converse about *all* Cauchy sequences.
-/

public section

open Filter Set Topology

namespace TopologicalSpace

/-- **Repeated stops and departures at a non-isolated limit.**
In a first-countable topological space $X$, the singleton $\{p\}$ is not open if and only
if some sequence $(u_n)_{n\ge0}$ converges to $p$ and has arbitrarily late indices $n$
with $u_n=u_{n+1}=p$ but $u_{n+2}\ne p$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.4, Exercise 2.4.8, p. 86, https://www.jirka.org/ra/. This characterization is derived here to
construct a Cauchy sequence whose step lengths keep increasing at arbitrarily late indices. -/
theorem not_isOpen_singleton_iff_exists_repeated_departures {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (p : X) : ¬ IsOpen ({p} : Set X) ↔
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 p) ∧
        ∃ᶠ n in atTop, u n = p ∧ u (n + 1) = p ∧ u (n + 2) ≠ p := by
  classical
  constructor
  · intro h
    have : NeBot (𝓝[≠] p) := ⟨fun hz ↦ h ((isOpen_singleton_iff_punctured_nhds p).mpr hz)⟩
    obtain ⟨v, hv⟩ := Filter.exists_seq_tendsto (𝓝[≠] p)
    obtain ⟨hvlim, hne⟩ := tendsto_nhdsWithin_iff.mp hv
    let u (n : ℕ) := if n % 3 = 2 then v n else p
    refine ⟨u, ?_, ?_⟩
    · apply tendsto_def.mpr
      intro s hs
      filter_upwards [hvlim.eventually hs] with n hn
      change (if n % 3 = 2 then v n else p) ∈ s
      split <;> first | exact hn | exact mem_of_mem_nhds hs
    · obtain ⟨K, hK⟩ := eventually_atTop.mp hne
      apply frequently_atTop.mpr
      intro N
      let t := max N K
      refine ⟨3 * t, by dsimp [t]; omega, ?_⟩
      have hn : v (3 * t + 2) ≠ p := hK _ (by dsimp [t]; omega)
      simp [u, show (3 * t + 2) % 3 = 2 by omega, hn]
  · rintro ⟨u, hu, h⟩ ho
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (ho.mem_nhds (mem_singleton p)))
    obtain ⟨n, hn, _, _, hnp⟩ := frequently_atTop.mp h N
    exact hnp (hN _ (show N ≤ n + 2 by omega))

end TopologicalSpace

namespace Metric

open TopologicalSpace

private lemma not_eventually_decreasing_steps {X : Type*} [MetricSpace X] {p : X} {u : ℕ → X}
    (h : ∃ᶠ n in atTop, u n = p ∧ u (n + 1) = p ∧ u (n + 2) ≠ p) :
    ¬ ∀ᶠ n in atTop, dist (u (n + 2)) (u (n + 1)) ≤ dist (u (n + 1)) (u n) := by
  apply not_eventually.mpr
  apply h.mono
  rintro n ⟨hn, hn', hn''⟩
  simp [hn, hn', hn'']

/-- **Complete metric spaces with eventually nonincreasing Cauchy step lengths.**
Let $(X,d)$ be a complete metric space. Its topology is discrete if and only if every
Cauchy sequence $(u_n)_{n\ge0}$ satisfies $d(u_{n+2},u_{n+1})\le d(u_{n+1},u_n)$ for
all sufficiently large $n$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.4, Exercise 2.4.8, p. 86, https://www.jirka.org/ra/. The exercise asks whether the step
inequality holds for all real Cauchy sequences. The complete-space characterization is derived
here. -/
theorem discreteTopology_iff_cauchy_steps_eventually_nonincreasing {X : Type*} [MetricSpace X]
    [CompleteSpace X] : DiscreteTopology X ↔ ∀ u : ℕ → X, CauchySeq u →
      ∀ᶠ n in atTop, dist (u (n + 2)) (u (n + 1)) ≤ dist (u (n + 1)) (u n) := by
  rw [discreteTopology_iff_isOpen_singleton]
  constructor
  · intro h u hu
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hu
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hp.eventually ((h p).mem_nhds (mem_singleton p)))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have h₀ : u n = p := hN n hn
    have h₁ : u (n + 1) = p := hN _ (by omega)
    have h₂ : u (n + 2) = p := hN _ (by omega)
    simp [h₀, h₁, h₂]
  · intro h p
    by_contra hno
    obtain ⟨u, hu, hf⟩ := (not_isOpen_singleton_iff_exists_repeated_departures p).mp hno
    exact not_eventually_decreasing_steps hf (h u hu.cauchySeq)

/-- **A real Cauchy sequence whose step lengths increase arbitrarily late.**
There exists a real Cauchy sequence $(u_n)_{n\ge0}$ for which no index $M$ satisfies
$|u_{n+2}-u_{n+1}|\le |u_{n+1}-u_n|$ for every $n\ge M$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.4, Exercise 2.4.8, p. 86, https://www.jirka.org/ra/. The counterexample, including the choice
of successive stops, is derived here; indices start at zero. -/
theorem exists_cauchySeq_not_eventually_nonincreasing_abs_sub :
    ∃ u : ℕ → ℝ, CauchySeq u ∧ ¬ ∃ M : ℕ, ∀ n ≥ M,
      |u (n + 2) - u (n + 1)| ≤ |u (n + 1) - u n| := by
  obtain ⟨u, hu, hf⟩ := (not_isOpen_singleton_iff_exists_repeated_departures (0 : ℝ)).mp
    (not_isOpen_singleton 0)
  exact ⟨u, hu.cauchySeq, fun h ↦ not_eventually_decreasing_steps hf (by
    simpa only [Real.dist_eq, eventually_atTop] using h)⟩

end Metric
