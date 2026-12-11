/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Polish

import MathlibExt.Probability.PositiveEmpiricalProcess.CheapCover
import MathlibExt.Probability.PositiveEmpiricalProcess.HalfSpace
import MathlibExt.Probability.PositiveEmpiricalProcess.TupleCounts
import MathlibExt.Probability.PositiveEmpiricalProcess.TupleLaw

/-!
# Tails of positive empirical processes

Park and Pham's theorem on positive empirical processes (Section 3.2): quantize a finite class of
essentially bounded functions into finitely many cells, cover the large scores of the count
multiset of the cells with cheap multisets, and replace each multiset by a half-space event of
the empirical process.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MathlibExt.PositiveEmpiricalProcess

local macro "𝔼⁻[" X:term "; " P:term "]" : term => `(∫⁻ ω, ↑($X ω) ∂$P)

open Classical in
/-- **Half-space covers of large empirical suprema.** There is \$L > 0\$ such that for \$N > 0\$,
independent random variables \$Y_1, \dots, Y_N\$ with law \$\nu\$ on a Polish space \$\mathbb{T}\$,
and a finite set \$\mathcal{F}\$ of measurable essentially bounded functions
\$\mathbb{T} \to [0, \infty)\$ with \$E = \mathbb{E}[\sup_{f \in \mathcal{F}} Z_f] \in (0, \infty)\$,
where \$Z_f = \frac{1}{N} \sum_i f(Y_i)\$, the event \$\sup_{f \in \mathcal{F}} Z_f \ge L E\$ is
covered by finitely many events \$\\{Z_g \ge t\\}\$ with \$g\$ measurable and \$t > 0\$ whose
probabilities sum to at most \$1/2\$. -/
public theorem exists_halfSpace_cover : ∃ L : ℝ≥0, 0 < L ∧ ∀ (N : ℕ), 0 < N →
    ∀ (𝕋 : Type*) [TopologicalSpace 𝕋] [PolishSpace 𝕋]
    [MeasurableSpace 𝕋] [BorelSpace 𝕋] (ν : Measure 𝕋) [IsProbabilityMeasure ν]
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (Y : Fin N → Ω → 𝕋),
    iIndepFun Y P → (∀ i, HasLaw (Y i) ν P) →
    ∀ (𝓕 : Set {f : 𝕋 → ℝ≥0 // Measurable f ∧ MemLp f ∞ ν}), Finite 𝓕 →
    0 < 𝔼⁻[⨆ f ∈ 𝓕, (fun ω' ↦ (N : ℝ≥0)⁻¹ * ∑ i : Fin N, (f : 𝕋 → ℝ≥0) (Y i ω'));
      P] →
    𝔼⁻[⨆ f ∈ 𝓕, (fun ω' ↦ (N : ℝ≥0)⁻¹ * ∑ i : Fin N, (f : 𝕋 → ℝ≥0) (Y i ω'));
      P] < ∞ →
    ∃ 𝓒 : Finset ({g : 𝕋 → ℝ≥0 // Measurable g} × {t : ℝ≥0 | t > 0}),
      {ω | ⨆ f ∈ 𝓕, (N : ℝ≥0)⁻¹ * ∑ i : Fin N, (f : 𝕋 → ℝ≥0) (Y i ω) ≥
          L * 𝔼⁻[⨆ f ∈ 𝓕, (fun ω' ↦ (N : ℝ≥0)⁻¹ * ∑ i : Fin N, (f : 𝕋 → ℝ≥0) (Y i ω'));
            P]} ⊆
        ⋃ c ∈ 𝓒, {ω | c.2 ≤ (N : ℝ≥0)⁻¹ * ∑ i : Fin N, (c.1 : 𝕋 → ℝ≥0) (Y i ω)}
      ∧ ∑ c : 𝓒, P {ω | c.val.2 ≤ (N : ℝ≥0)⁻¹ * ∑ i : Fin N, (c.val.1 : 𝕋 → ℝ≥0) (Y i ω)} ≤
        2⁻¹ := by
  sorry

end MathlibExt.PositiveEmpiricalProcess
