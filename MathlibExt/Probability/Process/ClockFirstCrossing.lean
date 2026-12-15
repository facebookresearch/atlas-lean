/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Compact

/-! # First crossings of an integrated clock -/

@[expose] public section

open Set
open scoped NNReal

namespace ProbabilityTheory

/-- **Whether a clock reaches its first threshold.** Let $c$ be a continuous nondecreasing
nonnegative clock on $[0,T]$. If $c(t)=a t$ whenever $c(s)$ is below $b$ for every $0\leq s<t$,
then $c(T)$ reaches $b$ exactly when the constant-rate clock $aT$ does. The clock's rate after
it reaches $b$ may change.

Source: derived here by considering the first time the continuous clock reaches the threshold. -/
theorem clock_threshold_iff_mul {c : ℝ≥0 → ℝ≥0} {T a b : ℝ≥0}
    (hc : ContinuousOn c (Icc 0 T)) (hm : MonotoneOn c (Icc 0 T))
    (hlinear : ∀ t ∈ Icc 0 T, (∀ s ∈ Ico 0 t, c s < b) → c t = a * t) :
    b ≤ c T ↔ b ≤ a * T := by
  have hT : T ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, le_rfl⟩
  constructor
  · intro h
    let A := Icc (0 : ℝ≥0) T ∩ c ⁻¹' Ici b
    have hA : IsClosed A := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hcA : IsCompact A := isCompact_Icc.of_isClosed_subset hA inter_subset_left
    obtain ⟨t, ht, hfirst⟩ := hcA.exists_isLeast ⟨T, hT, h⟩
    have ht' : c t = a * t := hlinear t ht.1 (fun s hs ↦ by
      by_contra! hge
      exact hs.2.not_ge (hfirst ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, hge⟩))
    have hh : b ≤ a * t := ht' ▸ ht.2
    exact hh.trans (mul_le_mul_of_nonneg_left ht.1.2 zero_le)
  · intro h
    by_contra! hfail
    have he := hlinear T hT (fun s hs ↦ (hm ⟨hs.1, hs.2.le⟩ hT hs.2.le).trans_lt hfail)
    exact hfail.not_ge (he.symm ▸ h)

/-- **First crossing among finitely many clocks.** Let $T\geq 0$ and let $i$ range over a
finite set. The clocks $c_i$ on $[0,T]$ are continuous and nondecreasing, the reference
clocks $g_i$ are nondecreasing on $[0,\infty)$, and each has a threshold $b_i$. All values
lie in a linearly ordered topological space with closed order. Assume $c_i(t)=g_i(t)$ for
every $i$ whenever $t\in[0,T]$ and $c_j(s)<b_j$ for all $j$ and all $0\leq s<t$.
Then some $c_i(T)$ is at least $b_i$ if and only if some $g_i(T)$ is at least $b_i$.

Source: derived here by taking the least point of the finite union of the crossing sets. -/
theorem exists_clock_threshold_iff_exists_reference {ι C : Type*} [Finite ι]
    [LinearOrder C] [TopologicalSpace C] [OrderClosedTopology C]
    {c g : ι → ℝ≥0 → C} {T : ℝ≥0} {b : ι → C}
    (hc : ∀ i, ContinuousOn (c i) (Icc 0 T)) (hm : ∀ i, MonotoneOn (c i) (Icc 0 T))
    (hg : ∀ i, Monotone (g i))
    (hlinear : ∀ t ∈ Icc 0 T, (∀ s ∈ Ico 0 t, ∀ i, c i s < b i) →
      ∀ i, c i t = g i t) :
    (∃ i, b i ≤ c i T) ↔ ∃ i, b i ≤ g i T := by
  let A := fun i ↦ Icc (0 : ℝ≥0) T ∩ c i ⁻¹' Ici (b i)
  have hT : T ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, le_rfl⟩
  constructor
  · rintro ⟨i, hi⟩
    have hclosed : IsClosed (⋃ j, A j) := isClosed_iUnion_of_finite
      (fun j ↦ (hc j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    have hcomp : IsCompact (⋃ j, A j) := isCompact_Icc.of_isClosed_subset hclosed (by
      intro u hu
      obtain ⟨j, hj⟩ := mem_iUnion.mp hu
      exact hj.1)
    obtain ⟨t, ht, hleast⟩ := hcomp.exists_isLeast ⟨T, mem_iUnion.mpr ⟨i, hT, hi⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    have hl := hlinear t hj.1 (fun s hs k ↦ by
      by_contra! hge
      exact hs.2.not_ge (hleast (mem_iUnion.mpr ⟨k, ⟨hs.1, hs.2.le.trans hj.1.2⟩, hge⟩))) j
    have ht' : b j ≤ g j t := hl ▸ hj.2
    exact ⟨j, ht'.trans (hg j hj.1.2)⟩
  · rintro ⟨i, hi⟩
    by_contra! hfail
    have hl := hlinear T hT
      (fun s hs j ↦ ((hm j) ⟨hs.1, hs.2.le⟩ hT hs.2.le).trans_lt (hfail j)) i
    exact (hfail i).not_ge (hl.symm ▸ hi)

/-- **First crossing among finitely many constant-rate clocks.** Let $T\geq 0$ and
let $(c_i)_i$ be a finite family of continuous, nondecreasing nonnegative clocks on $[0,T]$,
with rates $a_i\geq 0$ and thresholds $b_i\geq 0$. If $c_i(t)=a_it$ for every $i$ whenever
$t\in[0,T]$ and $c_j(s)<b_j$ for every $j$ and every $s\in[0,t)$, then some $c_i(T)\geq b_i$
if and only if some $a_iT\geq b_i$.

Source: derived here from comparison with monotone reference clocks. -/
theorem exists_clock_threshold_iff_exists_mul {ι : Type*} [Finite ι]
    {c : ι → ℝ≥0 → ℝ≥0} {T : ℝ≥0} {a b : ι → ℝ≥0}
    (hc : ∀ i, ContinuousOn (c i) (Icc 0 T)) (hm : ∀ i, MonotoneOn (c i) (Icc 0 T))
    (hlinear : ∀ t ∈ Icc 0 T, (∀ s ∈ Ico 0 t, ∀ i, c i s < b i) →
      ∀ i, c i t = a i * t) :
    (∃ i, b i ≤ c i T) ↔ ∃ i, b i ≤ a i * T :=
  exists_clock_threshold_iff_exists_reference hc hm
    (fun i _ _ h ↦ mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ a i)) hlinear

end ProbabilityTheory
