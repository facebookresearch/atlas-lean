/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Basic

/-!
# Hitting times of closed sets by continuous adapted processes

Let `u` be a process indexed by a densely ordered conditionally complete linear order `ι` with the
order topology and a countable dense subset, such as `ℝ≥0`, with values in a pseudo-extended-metric
space `E`, and with continuous paths. For a set `C ⊆ E` and a time `n`, Mathlib's
`hittingAfter u C n` is the first time `i ≥ n` with `u i ∈ C`, and `⊤` if there is none.

## Main results

* `hittingAfter_mem_of_isClosed`: for a closed set `C`, a finite hitting time is attained:
  the path is in `C` at that time.
* `hittingAfter_le_iff_of_isClosed`: for a closed set `C`, the hitting time is at most `i` exactly
  when the path visits `C` at some time in `[n, i]`.
* `isStoppingTime_hittingAfter_of_isClosed`: for an adapted process with continuous paths and a
  closed set `C`, the hitting time is a stopping time, for every filtration.

## Implementation notes

The stopping-time property needs no completeness or right-continuity of the filtration. For
`n ≤ t`, the path visits the closed set `C` during `[n, t]` exactly when, for every `k`, it is
within distance `1 / (k + 1)` of `C` at some time of the countable set made of `t` and of the
points of a countable dense set that lie in `[n, t]`: one direction uses the continuity of the
path at a visiting time, the other the minimum of the continuous function
`i ↦ infEDist (u i) C` on the compact interval `[n, t]`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace MathlibExt.Probability.HittingTimeClosed

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrder ι]
  [TopologicalSpace ι] [OrderTopology ι] [PseudoEMetricSpace E] {u : ι → Ω → E} {C : Set E}
  {n : ι} {ω : Ω}

/-- **A finite hitting time of a closed set is attained.** Let $\iota$ be a conditionally complete
linear order with the order topology, let $u = (u_i)_{i \in \iota}$ be a process with values in a
pseudo-extended-metric space $E$, and let $\omega$ be an outcome whose path $i \mapsto u_i(\omega)$
is continuous. For a closed set $C \subseteq E$ and $n \in \iota$, if the first time
$\tau(\omega) = \inf\{i \ge n : u_i(\omega) \in C\}$ is finite, then
$u_{\tau(\omega)}(\omega) \in C$.

Source: derived here. -/
theorem hittingAfter_mem_of_isClosed (hu : Continuous fun i => u i ω) (hC : IsClosed C)
    (h : hittingAfter u C n ω ≠ ⊤) : u (hittingAfter u C n ω).untopA ω ∈ C := by
  classical
  have hex : ∃ j, n ≤ j ∧ u j ω ∈ C := by
    by_contra hno
    push Not at hno
    exact h (hittingAfter_eq_top_iff.2 hno)
  have hS : IsClosed {i | n ≤ i ∧ u i ω ∈ C} := isClosed_Ici.inter (hC.preimage hu)
  have hmem := hS.csInf_mem hex ⟨n, fun _ hj => hj.1⟩
  rw [hittingAfter, ite_eq_left hex]
  simpa only [WithTop.untopA, WithTop.untopD_coe] using hmem.2

/-- **Hitting a closed set by a given time.** Let $\iota$ be a conditionally complete linear order
with the order topology, let $u = (u_i)_{i \in \iota}$ be a process with values in a
pseudo-extended-metric space $E$, and let $\omega$ be an outcome whose path $i \mapsto u_i(\omega)$
is continuous. For a closed set $C \subseteq E$ and $n, t \in \iota$, the first time
$\tau(\omega) = \inf\{i \ge n : u_i(\omega) \in C\}$ (with $\tau(\omega) = \infty$ when there is no
such $i$) satisfies $\tau(\omega) \le t$ exactly when $u_j(\omega) \in C$ for some $j \in [n, t]$.

Source: derived here. -/
theorem hittingAfter_le_iff_of_isClosed (hu : Continuous fun i => u i ω) (hC : IsClosed C)
    {t : ι} : hittingAfter u C n ω ≤ t ↔ ∃ j ∈ Icc n t, u j ω ∈ C := by
  constructor
  · intro h
    have htop : hittingAfter u C n ω ≠ ⊤ := fun h' => by simp [h'] at h
    have hle := le_hittingAfter (u := u) (s := C) (n := n) ω
    refine ⟨(hittingAfter u C n ω).untopA, ?_, hittingAfter_mem_of_isClosed hu hC htop⟩
    lift hittingAfter u C n ω to ι using htop with i' hi'
    simp only [WithTop.untopA, WithTop.untopD_coe]
    exact ⟨mod_cast hle, mod_cast h⟩
  · rintro ⟨j, hj, hjC⟩
    exact (hittingAfter_le_of_mem hj.1 hjC).trans (mod_cast hj.2)

/-- **Hitting times of closed sets by continuous adapted processes are stopping times.** Let
$\iota$ be a densely ordered conditionally complete linear order with the order topology and a
countable dense subset, such as $[0, \infty)$, let $(\mathcal F_i)_{i \in \iota}$ be a filtration,
and let $u = (u_i)_{i \in \iota}$ be an $(\mathcal F_i)$-adapted process with continuous paths in a
pseudo-extended-metric space $E$ whose open sets are measurable. For every closed set
$C \subseteq E$ and every $n \in \iota$, the first time $\tau = \inf\{i \ge n : u_i \in C\}$ (with
$\tau = \infty$ when there is no such $i$) is an $(\mathcal F_i)$-stopping time:
$\{\tau \le t\} \in \mathcal F_t$ for every $t \in \iota$. No completeness or right-continuity of
the filtration is needed.

Source: derived here. -/
theorem isStoppingTime_hittingAfter_of_isClosed [DenselyOrdered ι]
    [TopologicalSpace.SeparableSpace ι] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ℱ : Filtration ι m} (hu : Adapted ℱ u) (hcont : ∀ ω, Continuous fun i => u i ω)
    (hC : IsClosed C) (n : ι) : IsStoppingTime ℱ (hittingAfter u C n) := by
  intro t
  by_cases hnt : n ≤ t
  swap
  · have hempty : {ω | hittingAfter u C n ω ≤ t} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      exact hnt (mod_cast (le_hittingAfter (u := u) (s := C) (n := n) ω).trans h)
    rw [hempty]
    exact @MeasurableSet.empty _ (ℱ t)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  set D' : Set ι := insert t (D ∩ Icc n t) with hD'
  have hD'c : D'.Countable := (hDc.mono inter_subset_left).insert t
  have hD'sub : D' ⊆ Icc n t := by
    rintro q (rfl | hq)
    · exact ⟨hnt, le_rfl⟩
    · exact hq.2
  have heq : {ω | hittingAfter u C n ω ≤ t} =
      ⋂ k : ℕ, ⋃ q ∈ D', {ω | u q ω ∈ thickening (1 / ((k : ℝ) + 1)) C} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    rw [hittingAfter_le_iff_of_isClosed (hcont ω) hC]
    constructor
    · rintro ⟨j, hj, hjC⟩ k
      have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hW : IsOpen {i | u i ω ∈ thickening (1 / ((k : ℝ) + 1)) C} :=
        isOpen_thickening.preimage (hcont ω)
      have hjW : u j ω ∈ thickening (1 / ((k : ℝ) + 1)) C := self_subset_thickening hε C hjC
      rcases eq_or_lt_of_le hj.2 with hjt | hjt
      · exact ⟨t, mem_insert t _, hjt ▸ hjW⟩
      · obtain ⟨b, hjb, hb⟩ := exists_Ico_subset_of_mem_nhds (hW.mem_nhds hjW) ⟨t, hjt⟩
        obtain ⟨q, hqD, hq⟩ := hDd.exists_between (lt_min hjb hjt)
        refine ⟨q, mem_insert_of_mem t ⟨hqD, hj.1.trans hq.1.le, hq.2.le.trans
          (min_le_right _ _)⟩, hb ⟨hq.1.le, hq.2.trans_le (min_le_left _ _)⟩⟩
    · intro h
      have hφ : Continuous fun i => infEDist (u i ω) C := continuous_infEDist.comp (hcont ω)
      obtain ⟨j, hj, hmin⟩ := (isCompact_Icc (a := n) (b := t)).exists_isMinOn
        ⟨n, le_rfl, hnt⟩ hφ.continuousOn
      refine ⟨j, hj, ?_⟩
      have hzero : infEDist (u j ω) C = 0 := by
        refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hε)
        obtain ⟨q, hqD, hq⟩ := h k
        have h1 : infEDist (u j ω) C ≤ infEDist (u q ω) C := hmin (hD'sub hqD)
        have h2 : infEDist (u q ω) C < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
          mem_thickening_iff_infEDist_lt.1 hq
        have h3 : ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ (ε : ENNReal) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hk.le
        rw [zero_add]
        exact (h1.trans h2.le).trans h3
      rw [← hC.closure_eq]
      exact mem_closure_iff_infEDist_zero.2 hzero
  rw [heq]
  refine MeasurableSet.iInter fun k => MeasurableSet.biUnion hD'c fun q hq => ?_
  exact ℱ.mono (hD'sub hq).2 _ ((hu q) isOpen_thickening.measurableSet)

end MathlibExt.Probability.HittingTimeClosed
