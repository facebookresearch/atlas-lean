/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Absolute convergence loci of uniformly convergent series

Continuous nonnegative terms can encode any countable union of closed sets as a summability
locus, subject to any nonsummable nonnegative termwise bound. For a nonincreasing bound tending
to zero, opposite pairs give a series whose ordinary partial sums tend uniformly to zero.
-/

public section

open Set Filter Finset
open scoped Topology

namespace MathlibExt.AbsoluteConvergenceLocus

/-- **Absolute convergence of a series of continuous real functions holds on an Fσ set.**
On any topological space, the set where the absolute values of the terms form a summable
sequence is a countable union of closed sets. No convergence of the signed series is assumed.

Source: proved here. -/
theorem isGδ_compl_locus {X : Type*} [TopologicalSpace X] (u : ℕ → X → ℝ)
    (hu : ∀ n, Continuous (u n)) : IsGδ {x | Summable (fun n ↦ |u n x|)}ᶜ := by
  let S (n : ℕ) (x : X) := ∑ i ∈ range n, |u i x|
  have hc (n : ℕ) : Continuous (S n) := continuous_finsetSum _ fun i _ ↦ (hu i).abs
  apply isGδ_iff_eq_iInter_nat.mpr
  refine ⟨fun k ↦ ⋃ n : ℕ, {x | (k : ℝ) < S n x}, fun k ↦ isOpen_iUnion fun n ↦
    isOpen_lt continuous_const (hc n), ?_⟩
  ext x; simp only [mem_compl_iff, mem_ofPred_eq, mem_iInter, mem_iUnion]
  constructor
  · intro h k; by_contra! hs
    exact h (summable_of_sum_range_le (fun i ↦ abs_nonneg _) hs)
  · intro h hs
    obtain ⟨k, hk⟩ := exists_nat_gt (∑' i, |u i x|)
    obtain ⟨n, hn⟩ := h k
    exact ((hn.trans_le (hs.sum_le_tsum (range n) fun i _ ↦ abs_nonneg _)).trans hk).false

private lemma detector {X : Type*} [PseudoMetricSpace X] {F : Set X} (hF : IsClosed F) :
    ∃ v : X → ℝ, Continuous v ∧ (∀ x, 0 ≤ v x) ∧ (∀ x ∈ F, v x = 0) ∧
      ∀ x ∉ F, 0 < v x := by
  rcases F.eq_empty_or_nonempty with rfl | ne
  · exact ⟨fun _ ↦ 1, continuous_const, fun _ ↦ zero_le_one, by simp, by simp⟩
  · exact ⟨fun x ↦ Metric.infDist x F, Metric.continuous_infDist_pt F,
      fun _ ↦ Metric.infDist_nonneg, fun _ hx ↦ Metric.infDist_zero_of_mem hx,
      fun _ hx ↦ (hF.notMem_iff_infDist_pos ne).mp hx⟩

private lemma heights {X : Type*} [PseudoMetricSpace X] {s : Set X} (hs : IsGδ sᶜ) :
    ∃ H : ℕ → X → ℝ, (∀ n, Continuous (H n)) ∧
      (∀ x ∈ s, ∃ B ≥ (0 : ℝ), ∀ n, H n x ≤ B) ∧
      ∀ x ∉ s, Tendsto (fun n ↦ H n x) atTop atTop := by
  classical
  obtain ⟨U, ho, hU⟩ := hs.eq_iInter_nat
  choose v vc vn vz vp using fun i ↦ detector (ho i).isClosed_compl
  let term (n k : ℕ) (x : X) := (k : ℝ) + (n : ℝ)*v k x
  have ne (n : ℕ) : (range (n+1)).Nonempty := ⟨0, by simp⟩
  let H (n : ℕ) (x : X) := min (n : ℝ) (((range (n+1)).inf' (ne n) (term n)) x)
  refine ⟨H, fun n ↦ continuous_const.min (Continuous.finset_inf' (ne n) fun k _ ↦
    continuous_const.add ((vc k).const_mul _)), ?_, ?_⟩
  · intro x hx
    have ex : ∃ k, x ∉ U k := by
      by_contra! h
      have hx' : x ∈ sᶜ := hU.symm ▸ (mem_iInter.mpr h : x ∈ ⋂ i, U i)
      exact hx' hx
    obtain ⟨k, hk⟩ := ex; refine ⟨k, Nat.cast_nonneg _, fun n ↦ ?_⟩
    by_cases kn : k ≤ n
    · have hk' : v k x = 0 := vz k x hk
      apply (min_le_right ..).trans
      rw [Finset.inf'_apply]
      exact (Finset.inf'_le _ (mem_range.mpr (by omega : k < n+1))).trans
        (by simp [term, hk'])
    · exact (min_le_left ..).trans (by exact_mod_cast (by omega : n ≤ k))
  · intro x hx; have allU : ∀ k, x ∈ U k := mem_iInter.mp (hU ▸ (show x ∈ sᶜ from hx))
    apply Filter.tendsto_atTop.mpr; intro b; obtain ⟨m, hm⟩ := exists_nat_ge b
    have ev (k : ℕ) : ∀ᶠ n : ℕ in atTop, (m : ℝ) ≤ (n : ℝ)*v k x := by
      have pos := vp k x (by simpa using allU k)
      exact (tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_ge_atTop _
    filter_upwards [(range m).eventually_all.mpr (fun k _ ↦ ev k), eventually_ge_atTop m]
      with n hsmall hn
    apply hm.trans; apply le_min (by exact_mod_cast hn)
    rw [Finset.inf'_apply]; apply Finset.le_inf'; intro k _
    by_cases h : k < m
    · exact (hsmall k (mem_range.mpr h)).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · exact (show (m : ℝ) ≤ k by exact_mod_cast (by omega : m ≤ k)).trans
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (vn k x)))

/-- **Any Fσ set is the summability locus of nonnegative continuous terms under a divergent cap.**
Let $s$ be a countable union of closed sets in a pseudometric space. For every nonnegative
sequence $a_n$ with divergent sum, there exist continuous real functions $g_n$ with
$0\le g_n(x)\le a_n$ everywhere and $\sum_n g_n(x)<\infty$ exactly at the points of $s$.
The bounds $a_n$ need not be monotone or tend to zero.

Source: proved here. -/
theorem realize_nonnegative {X : Type*} [PseudoMetricSpace X] {s : Set X} (hs : IsGδ sᶜ)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (div : ¬ Summable a) :
    ∃ g : ℕ → X → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n x, g n x ∈ Icc 0 (a n)) ∧
      ∀ x, Summable (fun n ↦ g n x) ↔ x ∈ s := by
  obtain ⟨H, hc, bd, esc⟩ := heights hs
  let P : ℕ → X → ℝ := Nat.rec (fun _ ↦ 0)
    (fun n v x ↦ max (v x) (min (v x + a n) (H n x)))
  have next (n : ℕ) (x : X) : P (n+1) x = max (P n x) (min (P n x+a n) (H n x)) := rfl
  have cont (n : ℕ) : Continuous (P n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact ih.max ((ih.add continuous_const).min (hc n))
  let g := fun n x ↦ P (n+1) x - P n x
  have bounds (n : ℕ) (x : X) : g n x ∈ Icc 0 (a n) := by
    dsimp [g]; rw [next]; exact ⟨sub_nonneg.mpr (le_max_left ..), sub_le_iff_le_add.mpr
      (by rw [add_comm (a n)]; exact max_le (le_add_of_nonneg_right (ha n)) (min_le_left ..))⟩
  have tel (n : ℕ) (x : X) : ∑ i ∈ range n, g i x = P n x := by
    rw [show (∑ i ∈ range n, g i x) = P n x - P 0 x from sum_range_sub (fun i ↦ P i x) n]
    exact sub_zero _
  refine ⟨g, fun n ↦ (cont (n+1)).sub (cont n), bounds, fun x ↦ ⟨?_, ?_⟩⟩
  · intro summ; by_contra hx
    let B := ∑' i, g i x
    have leB (n : ℕ) : P n x ≤ B := by
      rw [← tel]; exact summ.sum_le_tsum _ fun i _ ↦ (bounds i x).1
    apply div; apply summ.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [(esc x hx).eventually_gt_atTop B] with n hn
    have hn' : P n x + a n ≤ H n x := by
      by_contra! high; have C := leB (n+1); rw [next, min_eq_right high.le] at C
      exact hn.not_ge ((le_max_right ..).trans C)
    dsimp [g]; rw [next, min_eq_left hn', max_eq_right (le_add_of_nonneg_right (ha n))]; ring
  · intro hx; obtain ⟨B, hB, h⟩ := bd x hx
    apply summable_of_sum_range_le (fun n ↦ (bounds n x).1) (c := B)
    intro n; rw [tel]; induction n with
    | zero => exact hB
    | succ n ih => rw [next]; exact max_le ih ((min_le_right ..).trans (h n))

/-- **A decreasing null envelope determines the absolute convergence loci of uniform zero series.**
Let $X$ be a pseudometric space and $a_n$ a nonnegative nonincreasing real sequence tending
to zero. There are continuous terms on $X$ bounded in absolute value by $a_n$, with partial sums
converging uniformly to zero and absolute convergence locus $s$, exactly when $s$ is Fσ and either
$\sum_n a_n$ diverges or $s=X$.

Source: proved here. -/
theorem uniform_zero_locus_iff {X : Type*} [PseudoMetricSpace X] (s : Set X) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (decr : Antitone a) (null : Tendsto a atTop (𝓝 0)) :
    (∃ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n x, |f n x| ≤ a n) ∧
      TendstoUniformly (fun N x ↦ ∑ n ∈ range N, f n x) 0 atTop ∧
      s = {x | Summable (fun n ↦ |f n x|)}) ↔ IsGδ sᶜ ∧ (Summable a → s = univ) := by
  constructor
  · rintro ⟨f,cont,bound,_,rfl⟩; refine ⟨isGδ_compl_locus f cont, fun summ ↦ ?_⟩
    exact eq_univ_iff_forall.mpr fun x ↦ summ.of_nonneg_of_le (fun n ↦ abs_nonneg _) (bound · x)
  · rintro ⟨hs, whole⟩; by_cases summ : Summable a
    · exact ⟨fun _ _ ↦ 0, fun _ ↦ continuous_const, fun n _ ↦ by simpa using ha n,
        by
          apply Metric.tendstoUniformly_iff.mpr; intro ε he
          exact .of_forall fun n x ↦ by simpa using he, by simp [whole summ]⟩
    have oddDiv : ¬ Summable (fun n : ℕ ↦ a (2*n+1)) := by
      intro oddSum; apply summ; apply Summable.even_add_odd _ oddSum
      apply (summable_nat_add_iff (f := fun n ↦ a (2*n)) 1).mp
      exact oddSum.of_nonneg_of_le (fun _ ↦ ha _) (fun n ↦ decr (by omega))
    obtain ⟨g, gc, gb, locus⟩ := realize_nonnegative hs _ (fun n ↦ ha _) oddDiv
    let f := fun k x ↦ if k%2 = 0 then g (k/2) x else -g (k/2) x
    have even (n : ℕ) (x : X) : f (2*n) x = g n x := by simp [f]
    have odd (n : ℕ) (x : X) : f (2*n+1) x = -g n x := by simp [f, Nat.add_div]
    have absPair (k : ℕ) (x : X) : |f k x| = g (k/2) x := by
      dsimp [f]; split <;> simp [abs_of_nonneg (gb _ x).1]
    have cancel (n : ℕ) (x : X) : ∑ k ∈ range (2*n), f k x = 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ,
          ih, even, odd]; ring
    refine ⟨f, fun k ↦ ?_, fun k x ↦ ?_, ?_, ?_⟩
    · dsimp [f]; split <;> first | exact gc _ | exact (gc _).neg
    · rw [absPair]; exact (gb _ x).2.trans (decr (by omega))
    · rw [Metric.tendstoUniformly_iff]; intro ε he
      filter_upwards [null.eventually_lt_const he] with N hN x
      rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
      rcases (show N = 2*(N/2) ∨ N = 2*(N/2)+1 by omega) with h | h
      · conv_lhs => arg 1; arg 1; rw [h]
        rw [cancel]; simpa using he
      · have eq : ∑ k ∈ range N, f k x = g (N/2) x := by
          conv_lhs => arg 1; rw [h]
          rw [sum_range_succ, cancel, even, zero_add]
        rw [eq, abs_of_nonneg (gb _ x).1]; exact (gb _ x).2.trans_lt (by simpa only [← h] using hN)
    · ext x; change x ∈ s ↔ Summable (fun k ↦ |f k x|)
      rw [← locus x]; constructor
      · intro hg; apply Summable.even_add_odd
        · exact hg.congr fun n ↦ by simp [even, abs_of_nonneg (gb n x).1]
        · exact hg.congr fun n ↦ by simp [odd, abs_of_nonneg (gb n x).1]
      · intro h
        have inj : Function.Injective (fun n : ℕ ↦ 2*n) := by intro i j e; dsimp at e; omega
        exact (h.comp_injective inj).congr fun n ↦ by simp [even, abs_of_nonneg (gb n x).1]

end MathlibExt.AbsoluteConvergenceLocus
