/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The Hausdorff error of nested compact approximations

A decreasing directed family of nonempty compact sets converges to its intersection. The error
at a fixed stage is exactly the least upper bound of its distances to later stages. On the real
line even nested closed intervals can have any prescribed decreasing nonnegative null error.
-/

public section

open Set Filter Topology TopologicalSpace

namespace Metric

variable {X ι : Type*} [MetricSpace X] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

private abbrev NC (X : Type*) [TopologicalSpace X] := TopologicalSpace.NonemptyCompacts X

private lemma finite_gap (A B : NC X) : hausdorffEDist (A : Set X) B ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty A.isCompact.isBounded
    B.isCompact.isBounded

private lemma nested_dist_bounds {A B C : NC X} (hAB : A ≤ B) (hBC : B ≤ C) :
    dist C B ≤ dist C A ∧ dist B A ≤ dist C A := by
  have hb {x : X} (hx : x ∈ C) := infDist_le_hausdorffDist_of_mem hx (finite_gap C A)
  constructor
  · apply hausdorffDist_le_of_infDist hausdorffDist_nonneg
    · exact fun x hx ↦ (infDist_le_infDist_of_subset (x := x) hAB A.nonempty).trans (hb hx)
    · exact fun x hx ↦ (infDist_zero_of_mem (hBC hx)).trans_le hausdorffDist_nonneg
  · apply hausdorffDist_le_of_infDist hausdorffDist_nonneg
    · exact fun _ hx ↦ hb (hBC hx)
    · exact fun x hx ↦ (infDist_zero_of_mem (hAB hx)).trans_le hausdorffDist_nonneg

/-- **A decreasing directed family of nonempty compact sets converges to its intersection.**
Let $K_i$ be nonempty compact subsets of a metric space, indexed by a nonempty directed
preorder, with $K_j\subseteq K_i$ whenever $i\le j$. Their intersection is nonempty and
compact, and the family converges to it in the Hausdorff metric. Completeness of the ambient
space is not required.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.4, Exercise 7.4.10, p. 286,
https://www.jirka.org/ra/, poses nonemptiness of the intersection for a decreasing sequence of
nonempty compact sets in a complete metric space. The Hausdorff convergence is an extension. -/
theorem exists_hausdorff_limit_iInter_of_antitone (K : ι → TopologicalSpace.NonemptyCompacts X)
    (hK : Antitone K) : ∃ L : TopologicalSpace.NonemptyCompacts X,
      (L : Set X) = ⋂ i, (K i : Set X) ∧ Tendsto K atTop (𝓝 L) := by
  let F (i : ι) := (K i : Set X)
  have hF : Antitone F := fun _ _ h ↦ hK h
  have hne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hF.directed_ge
    (fun i ↦ (K i).nonempty) (fun i ↦ (K i).isCompact) (fun i ↦ (K i).isCompact.isClosed)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let L : NC X := ⟨⟨⋂ i, F i, (K i₀).isCompact.of_isClosed_subset
    (isClosed_iInter fun i ↦ (K i).isCompact.isClosed) (iInter_subset _ i₀)⟩, hne⟩
  refine ⟨L, rfl, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let V := {x : X | infDist x L < ε / 2}
  have hV : V ∈ 𝓝ˢ (⋂ i, F i) :=
    (isOpen_lt (continuous_infDist_pt _) continuous_const).mem_nhdsSet.mpr fun x hx ↦
      (infDist_zero_of_mem (show x ∈ (L : Set X) from hx)).trans_lt (half_pos hε)
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact hF.directed_ge (fun j ↦ (K j).isCompact) hV
  filter_upwards [eventually_ge_atTop i] with j hj
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply hausdorffDist_le_of_infDist (half_pos hε).le
  · exact fun x hx ↦ (hi (hF hj hx)).le
  · exact fun x hx ↦ (infDist_zero_of_mem (iInter_subset F j hx)).trans_le (half_pos hε).le

/-- **The error to the compact intersection is the sharp bound on all later displacements.**
With nonempty compact sets decreasing over a nonempty directed preorder, fix a stage $i$.
The least upper bound of $d_H(K_i,K_j)$ over all $j\ge i$ is $d_H(K_i,\bigcap_j K_j)$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.4, Exercise 7.4.10, p. 286,
https://www.jirka.org/ra/, asks about existence of a common point, not a numerical bound. -/
theorem isLUB_tail_dist_to_compact_intersection (K : ι → TopologicalSpace.NonemptyCompacts X)
    (hK : Antitone K) (i : ι) : IsLUB ((fun j ↦ dist (K i) (K j)) '' Ici i)
      (hausdorffDist (K i) (⋂ j, (K j : Set X))) := by
  obtain ⟨L, he, ht⟩ := exists_hausdorff_limit_iInter_of_antitone K hK
  rw [← he, ← TopologicalSpace.NonemptyCompacts.dist_eq]
  constructor
  · rintro _ ⟨j, hj, rfl⟩
    exact (nested_dist_bounds (A := L) (B := K j) (C := K i)
      (fun x hx ↦ iInter_subset (fun a ↦ (K a : Set X)) j (he ▸ hx)) (hK hj)).1
  · intro R hR
    exact le_of_tendsto (tendsto_const_nhds.dist ht) ((eventually_ge_atTop i).mono
      (fun j hj ↦ hR (mem_image_of_mem _ hj)))

/-- **Exactly the decreasing nonnegative null sequences occur as nested compact errors.**
For a real sequence $r_n$, there are nested nonempty compact subsets of the line with
intersection $\{0\}$ and Hausdorff distances $r_n$ to that singleton precisely when
$r_n\ge0$, $r_n$ is nonincreasing, and $r_n\to0$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.4, Exercise 7.4.10, p. 286,
https://www.jirka.org/ra/, concerns the nonempty intersection; the example $[0,r_n]$ and the
classification of possible errors are additional results. -/
theorem exists_nested_real_compacts_error_iff (r : ℕ → ℝ) :
    (∃ K : ℕ → TopologicalSpace.NonemptyCompacts ℝ, Antitone K ∧
      (⋂ n, (K n : Set ℝ)) = {0} ∧ ∀ n, hausdorffDist (K n : Set ℝ) {0} = r n) ↔
      (∀ n, 0 ≤ r n) ∧ Antitone r ∧ Tendsto r atTop (𝓝 0) := by
  constructor
  · rintro ⟨K, hK, he, hr⟩
    obtain ⟨L, hL, ht⟩ := exists_hausdorff_limit_iInter_of_antitone K hK
    have h0 := hL.trans he
    have hd (n : ℕ) : dist (K n) L = r n := by
      rw [TopologicalSpace.NonemptyCompacts.dist_eq, h0, hr]
    refine ⟨fun n ↦ (hd n) ▸ dist_nonneg, ?_, ?_⟩
    · intro i j hij
      rw [← hd j, ← hd i]
      exact (nested_dist_bounds (A := L) (B := K j) (C := K i)
        (fun x hx ↦ iInter_subset (fun a ↦ (K a : Set ℝ)) j (hL ▸ hx)) (hK hij)).2
    · simpa only [dist_self, hd] using ht.dist (tendsto_const_nhds (x := L))
  · rintro ⟨hr, hmono, ht⟩
    let K (n : ℕ) : NC ℝ := ⟨⟨Icc 0 (r n), isCompact_Icc⟩, nonempty_Icc.mpr (hr n)⟩
    refine ⟨K, fun i j hij ↦ Icc_subset_Icc_right (hmono hij), ?_, ?_⟩
    · apply eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_iInter.mpr (fun n ↦ ⟨le_rfl, hr n⟩), ?_⟩
      intro x hx
      have h (n : ℕ) : x ∈ Icc 0 (r n) := mem_iInter.mp hx n
      exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun n ↦ (h n).2)) (h 0).1
    · intro n
      have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded (K n).nonempty
        (singleton_nonempty (0 : ℝ)) (K n).isCompact.isBounded (isCompact_singleton.isBounded)
      apply le_antisymm
      · apply hausdorffDist_le_of_infDist (hr n)
        · intro x hx
          rw [infDist_singleton, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
          exact hx.2
        · rintro _ rfl
          exact (infDist_zero_of_mem (show 0 ∈ (K n : Set ℝ) from ⟨le_rfl, hr n⟩)).trans_le (hr n)
      · have hm : r n ∈ (K n : Set ℝ) := ⟨hr n, le_rfl⟩
        have hl := infDist_le_hausdorffDist_of_mem hm hfin
        simpa [infDist_singleton, Real.dist_eq, abs_of_nonneg (hr n)] using hl

end Metric
