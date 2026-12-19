/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Prescribed visits and cluster sets with vanishing jumps

In a connected metric space one can interpolate a sequence by inserting finitely many points
between successive visits, so that the jumps tend to zero. This realizes the closure of a
nonempty connected separable set as a cluster set without stepping outside the set.
-/

public section

open Set Filter Metric TopologicalSpace
open scoped Topology

namespace MathlibExt.SmallSteps

variable {X : Type*} [PseudoMetricSpace X]

private def Reach (ε : ℝ) (x y : X) : Prop :=
  ∃ (l : ℕ) (w : ℕ → X), 0 < l ∧ w 0 = x ∧ w l = y ∧ ∀ i < l, dist (w i) (w (i + 1)) < ε

private lemma append_step {ε : ℝ} {x y z : X} (hy : Reach ε x y) (hz : dist y z < ε) :
    Reach ε x z := by
  obtain ⟨l, w, hl, hx, he, hw⟩ := hy
  refine ⟨l + 1, fun i ↦ if i ≤ l then w i else z, by omega, by simpa, by simp, ?_⟩
  intro i hi
  by_cases h : i < l
  · simpa [h.le, Nat.succ_le_of_lt h] using hw i h
  · have : i = l := by omega
    subst i; simpa [he] using hz

private lemma reach_of_preconnected [PreconnectedSpace X] (ε : ℝ) (hε : 0 < ε) (x y : X) :
    Reach ε x y := by
  let V := {z | Reach ε x z}
  have hopen : IsOpen V := Metric.isOpen_iff.mpr fun z hz ↦
    ⟨ε, hε, fun t ht ↦ append_step hz (by simpa [dist_comm] using mem_ball.mp ht)⟩
  have hcomp : IsOpen Vᶜ := Metric.isOpen_iff.mpr fun z hz ↦
    ⟨ε, hε, fun t ht h ↦ hz (append_step h (mem_ball.mp ht))⟩
  have hx : x ∈ V := ⟨1, fun _ ↦ x, by decide, rfl, rfl, fun _ _ ↦ by simpa using hε⟩
  have heq : V = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hcomp, hopen⟩ ⟨x, hx⟩
  change y ∈ V
  rw [heq]; exact mem_univ y

/-- **Prescribed visits can be interpolated with vanishing jumps.**
In a preconnected pseudometric space, for every sequence $v$ there is a sequence $u$ starting
at $v_0$ and strictly increasing visit times starting at zero, at which $u$ takes the successive
prescribed values of $v$. The distance between consecutive terms of $u$ tends to zero.

Source: proved here. Related: Jiří Lebl, *Basic Analysis II*, v6.3, §11.1, Exercise 11.1.7,
p. 143, https://www.jirka.org/ra/, asks for a convergent subsequence of a bounded complex
sequence, not for the construction of an interpolating sequence. -/
theorem exists_small_step_interpolation [PreconnectedSpace X] (v : ℕ → X) :
    ∃ (u : ℕ → X) (B : ℕ → ℕ), StrictMono B ∧ B 0 = 0 ∧ (∀ n, u (B n) = v n) ∧
      Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0) := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  choose l w hl hw₀ hw₁ hstep using fun n ↦
    reach_of_preconnected (ε n) (by dsimp [ε]; positivity) (v n) (v (n + 1))
  let B : ℕ → ℕ := fun n ↦ ∑ j ∈ Finset.range n, l j
  have b₀ : B 0 = 0 := by simp [B]
  have next (n : ℕ) : B (n + 1) = B n + l n := Finset.sum_range_succ ..
  have inc : StrictMono B := strictMono_nat_of_lt_succ fun n ↦ by
    rw [next]; exact Nat.lt_add_of_pos_right (hl n)
  have block (t : ℕ) : ∃ j, B j ≤ t ∧ t < B (j + 1) := by
    obtain ⟨j, _, hj⟩ := inc.tendsto_atTop.exists_le_lt_succ (a := 0) (x := t) (by simp [b₀])
    exact ⟨j, hj⟩
  choose I hI₀ hI₁ using block
  have index {t j : ℕ} (h₀ : B j ≤ t) (h₁ : t < B (j + 1)) : I t = j := by
    apply le_antisymm
    · by_contra! h; exact (inc.monotone (Nat.succ_le_of_lt h)).not_gt (lt_of_le_of_lt (hI₀ t) h₁)
    · by_contra! h; exact (inc.monotone (Nat.succ_le_of_lt h)).not_gt (lt_of_le_of_lt h₀ (hI₁ t))
  let u (t : ℕ) := w (I t) (t - B (I t))
  have start (j : ℕ) : u (B j) = v j := by simp [u, index le_rfl (inc (Nat.lt_succ_self j)), hw₀]
  have slice (j k : ℕ) (hk : k ≤ l j) : u (B j + k) = w j k := by
    rcases hk.lt_or_eq with h | rfl
    · have e := index (Nat.le_add_right (B j) k) (by rw [next]; omega : B j + k < B (j + 1))
      simp [u, e]
    · rw [← next, start, hw₁]
  refine ⟨u, B, inc, b₀, start, Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ)
  filter_upwards [eventually_ge_atTop (B N)] with t ht
  let j := I t
  have hj : N ≤ j := by
    by_contra! h
    exact (lt_of_lt_of_le (hI₁ t) (inc.monotone (Nat.succ_le_of_lt h))).not_ge ht
  let k := t - B j
  have eq : B j + k = t := Nat.add_sub_of_le (hI₀ t)
  have hk : k < l j := by have h := hI₁ t; change t < B (j + 1) at h; rw [next] at h; omega
  have hnext : B j + (k + 1) = t + 1 := by omega
  have hd := hstep j k hk
  rw [← slice j k hk.le, ← slice j (k + 1) (Nat.succ_le_of_lt hk), eq, hnext] at hd
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hd.trans (hN j hj)

/-- **Vanishing jumps realize the closure of a separable connected set as a cluster set.**
Let $S$ be a nonempty connected separable subset of a pseudometric space. A sequence can be chosen
inside $S$ so that its jumps tend to zero and its set of subsequential limits is exactly the
closure of $S$. No compactness or path connectedness is assumed.

Source: proved here. Compare Jiří Lebl, *Basic Analysis II*, v6.3, §11.1, Exercise 11.1.7,
p. 143, https://www.jirka.org/ra/, about subsequence existence for bounded sequences in the
complex plane. Here the cluster set is prescribed in advance. -/
theorem exists_small_step_clusterSet_eq_closure {S : Set X} (hc : IsConnected S)
    (hs : IsSeparable S) : ∃ u : ℕ → X, (∀ n, u n ∈ S) ∧
      Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0) ∧
      {x | MapClusterPt x atTop u} = closure S := by
  let : Nonempty S := hc.nonempty.to_subtype
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  let : SeparableSpace S := hs.separableSpace
  obtain ⟨v, hv⟩ := exists_dense_seq S
  obtain ⟨u, B, inc, _, hit, hj⟩ := exists_small_step_interpolation (fun n ↦ v n.unpair.1)
  refine ⟨fun n ↦ (u n : X), fun n ↦ (u n).property, hj, ?_⟩
  ext x; change MapClusterPt x atTop (fun n ↦ (u n : X)) ↔ _
  rw [mapClusterPt_atTop_iff_forall_mem_closure]
  constructor
  · intro h; exact closure_mono (image_subset_iff.mpr (fun n _ ↦ (u n).property)) (h 0)
  · intro hx N; apply closure_minimal _ isClosed_closure hx
    intro y hy; apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨_, ⟨j, rfl⟩, hjv⟩ := Metric.mem_closure_iff.mp (hv ⟨y, hy⟩) ε hε
    let k := Nat.pair j N
    have hB : N ≤ B k := (Nat.right_le_pair j N).trans (inc.id_le k)
    refine ⟨(u (B k) : X), mem_image_of_mem _ (show B k ∈ Ici N from hB), ?_⟩
    change dist y (v j : X) < ε at hjv
    simpa only [hit, k, Nat.unpair_pair] using hjv

end MathlibExt.SmallSteps
