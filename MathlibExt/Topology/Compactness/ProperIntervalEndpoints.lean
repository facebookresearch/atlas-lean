/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Sequences

/-!
# Proper self-maps of the open unit interval

The sets of points at least $\varepsilon$ away from both endpoints are compact. Conversely,
every compact subset is contained in one of them. This turns the compact-preimage definition
of properness into a quantitative condition near the endpoints.
-/

public section

open Set Filter Topology

namespace Real

local notation "I" => Ioo (0 : ℝ) 1
local notation "D" => (fun x : I ↦ min (x : ℝ) (1 - (x : ℝ)))

private theorem continuous_endpoint_distance : Continuous D :=
  continuous_subtype_val.min (continuous_const.sub continuous_subtype_val)

private theorem endpoint_distance_pos (x : I) : 0 < D x := lt_min x.2.1 (sub_pos.mpr x.2.2)

private theorem isCompact_endpoint_core {ε : ℝ} (he : 0 < ε) : IsCompact {x : I | ε ≤ D x} := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have heq : Subtype.val '' {x : I | ε ≤ D x} = Icc ε (1 - ε) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ε ≤ min (y : ℝ) (1 - (y : ℝ)) at hy
      obtain ⟨h₁, h₂⟩ := le_min_iff.mp hy
      exact ⟨h₁, by linarith⟩
    · intro hx
      have hh : x ∈ I := ⟨lt_of_lt_of_le he hx.1, by linarith [hx.2]⟩
      exact ⟨⟨x, hh⟩, le_min hx.1 (by dsimp; linarith [hx.2]), rfl⟩
  rw [heq]
  exact isCompact_Icc

private theorem exists_endpoint_distance_lower_bound {s : Set I} (hs : IsCompact s) :
    ∃ δ > 0, ∀ x ∈ s, δ ≤ D x := by
  by_cases h : s.Nonempty
  · obtain ⟨x, _, hm⟩ := hs.exists_isMinOn h continuous_endpoint_distance.continuousOn
    exact ⟨D x, endpoint_distance_pos x, fun _ hy ↦ hm hy⟩
  · exact ⟨1, zero_lt_one, fun x hx ↦ (h ⟨x, hx⟩).elim⟩

/-- **Properness in terms of distance to the nearer endpoint.**
For $x\in(0,1)$ write $d(x)=\min(x,1-x)$. A continuous map $f:(0,1)\to(0,1)$ is proper
if and only if, for each $\varepsilon>0$, some $\delta>0$ satisfies
$d(x)<\delta\Rightarrow d(f(x))<\varepsilon$ for every $x\in(0,1)$.

Source: A subsequence assertion at zero is posed as an exercise in Jiří Lebl, *Basic Analysis I*,
v6.3, §7.5, Exercise 7.5.7, p. 294, https://www.jirka.org/ra/. The two-sided quantitative
criterion and its converse are derived here. -/
theorem isProperMap_iff_endpoint_distance {f : I → I} (hf : Continuous f) : IsProperMap f ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x : I, D x < δ → D (f x) < ε := by
  constructor
  · intro hp ε he
    obtain ⟨δ, hd, hb⟩ := exists_endpoint_distance_lower_bound
      (hp.isCompact_preimage (isCompact_endpoint_core he))
    refine ⟨δ, hd, fun x hx ↦ lt_of_not_ge ?_⟩
    exact fun h ↦ hx.not_ge (hb x h)
  · intro h
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hf, ?_⟩
    intro K hK
    obtain ⟨ε, he, hb⟩ := exists_endpoint_distance_lower_bound hK
    obtain ⟨δ, hd, hp⟩ := h ε he
    refine (isCompact_endpoint_core hd).of_isClosed_subset (hK.isClosed.preimage hf) ?_
    intro x hx
    exact le_of_not_gt fun hh ↦ (hp x hh).not_ge (hb (f x) hx)

/-- **Escape toward either endpoint under a proper interval map.**
Let $f:(0,1)\to(0,1)$ be continuous and proper, and let $x_n\in(0,1)$. If
$\min(x_n,1-x_n)\to0$, then $\min(f(x_n),1-f(x_n))\to0$. For every strictly increasing
sequence of indices $j$, the subsequence $f(x_{j(n)})$ has no limit in $(0,1)$.

Source: The case $x_n\to0$ and the absence of an interior subsequential limit are posed as an
exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §7.5, Exercise 7.5.7, p. 294,
https://www.jirka.org/ra/. The boundary-distance statement, which permits alternating
approaches to the two endpoints, is derived here. -/
theorem tendsto_endpoint_distance_and_no_interior_subseq {f : I → I} (hp : IsProperMap f)
    {u : ℕ → I} (h : Tendsto (fun n ↦ D (u n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ D (f (u n))) atTop (𝓝 0) ∧
      ∀ j : ℕ → ℕ, StrictMono j → ¬ ∃ a : I, Tendsto (fun n ↦ f (u (j n))) atTop (𝓝 a) := by
  have H : Tendsto (fun n ↦ D (f (u n))) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans (endpoint_distance_pos _), ?_⟩
    intro ε he
    obtain ⟨δ, hd, hb⟩ := (isProperMap_iff_endpoint_distance hp.continuous).mp hp ε he
    exact (h.eventually_lt_const hd).mono fun n hn ↦ hb _ hn
  refine ⟨H, ?_⟩
  rintro j hj ⟨a, ha⟩
  have hz := tendsto_nhds_unique (H.comp hj.tendsto_atTop)
    (continuous_endpoint_distance.continuousAt.tendsto.comp ha)
  exact (endpoint_distance_pos a).ne hz

/-- **No interior image subsequence above a sequence approaching zero.**
Suppose $f:(0,1)\to(0,1)$ is continuous and proper and $x_n\in(0,1)$ tends to zero in
$\mathbb R$. No subsequence of $f(x_n)$ converges to a point of the open unit interval.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §7.5,
Exercise 7.5.7, p. 294, https://www.jirka.org/ra/. -/
theorem no_interior_image_subseq_of_tendsto_zero {f : I → I} (hp : IsProperMap f) {u : ℕ → I}
    (h : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 0)) :
    ∀ j : ℕ → ℕ, StrictMono j → ¬ ∃ a : I, Tendsto (fun n ↦ f (u (j n))) atTop (𝓝 a) := by
  apply (tendsto_endpoint_distance_and_no_interior_subseq hp ?_).2
  exact squeeze_zero' (Eventually.of_forall fun n ↦ (endpoint_distance_pos _).le)
    (Eventually.of_forall fun n ↦ min_le_left _ _) h

end Real
