/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Series.RiemannRearrangement
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.Nat

/-!
# Selecting finitely many terms of an ordered series

The cost of a finite selection is its number of switches between selected and omitted
neighbors (not counting a switch before index zero). Each switch contributes one signed
partial sum. This gives an exact amplification factor, as well as a criterion for a
sequence of selections to preserve every ordered sum.
-/

public section

noncomputable section

open Filter Finset Topology
open MathlibExt.Analysis.Series.RiemannRearrangementWanted
open scoped ZeroAtInfty

namespace RealSeries

private abbrev before (s : Finset ℕ) := s.preimage Nat.succ Nat.succ_injective.injOn
private abbrev pos (s : Finset ℕ) := s \ before s
private abbrev neg (s : Finset ℕ) := before s \ s

/-- **Number of membership switches along a finite selection of series indices.**
For a finite subset $S$ of the nonnegative integers, count adjacent pairs $k,k+1$ with
exactly one index in $S$. No switch is counted to the left of zero.

Source: defined here. -/
@[expose] def selectionSwitches (s : Finset ℕ) : ℕ :=
  let t := s.preimage Nat.succ Nat.succ_injective.injOn
  (s \ t).card + (t \ s).card

private abbrev ps {G : Type*} [AddCommGroup G] (a : ℕ → G) (n : ℕ) := ∑ k ∈ range n, a k
private def prev {G : Type*} [Zero G] (f : ℕ → G) : ℕ → G
  | 0 => 0
  | k+1 => f k
private abbrev diff {G : Type*} [AddCommGroup G] (f : ℕ → G) (k : ℕ) := f k - prev f k
private abbrev act {G : Type*} [AddCommGroup G] (s : Finset ℕ) (f : ℕ → G) :=
  (∑ k ∈ pos s, f k) - ∑ k ∈ neg s, f k

private lemma summation {G : Type*} [AddCommGroup G] (s : Finset ℕ) (f : ℕ → G) :
    ∑ k ∈ s, diff f k = act s f := by
  rw [show act s f = (∑ k ∈ s, f k) - ∑ k ∈ before s, f k from sum_sdiff_sub_sum_sdiff]
  unfold diff; rw [sum_sub_distrib]
  rw [← sum_preimage Nat.succ s Nat.succ_injective.injOn (prev f) (by
    intro k _ h; cases k with
    | zero => rfl
    | succ k => exact (h ⟨k,rfl⟩).elim)]
  rfl

private lemma partial_diff {G : Type*} [AddCommGroup G] (f : ℕ → G) (k : ℕ) :
    ps (diff f) (k+1) = f k := by
  induction k with
  | zero => simp [ps,diff,prev]
  | succ k ih => rw [show ps (diff f) (k+1+1) = ps (diff f) (k+1) + diff f (k+1) from
                        sum_range_succ .., ih]; simp [diff, prev]

private lemma bound {G : Type*} [SeminormedAddCommGroup G] (s : Finset ℕ) (f : ℕ → G) {B : ℝ}
    (h : ∀ k, k ∈ pos s ∨ k ∈ neg s → ‖f k‖ ≤ B) : ‖act s f‖ ≤ selectionSwitches s * B := by
  calc _ ≤ ‖∑ k ∈ pos s, f k‖ + ‖∑ k ∈ neg s, f k‖ := norm_sub_le ..
    _ ≤ (∑ _k ∈ pos s, B) + ∑ _k ∈ neg s, B := add_le_add
          ((norm_sum_le ..).trans (sum_le_sum fun k hk ↦ h k (Or.inl hk)))
          ((norm_sum_le ..).trans (sum_le_sum fun k hk ↦ h k (Or.inr hk)))
    _ = _ := by simp [selectionSwitches, nsmul_eq_mul, add_mul]

private noncomputable def probe (s : Finset ℕ) : C₀(ℕ, ℝ) where
  toFun k := if k ∈ pos s then 1 else if k ∈ neg s then -1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_atTop]; apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop ((s ∪ before s).sup id)] with k hk
    have hh : k ∉ s ∪ before s := fun h ↦ hk.not_ge (le_sup (f := id) h)
    simp only [mem_union, not_or] at hh
    simp [hh]

private lemma probe_bound (s : Finset ℕ) (k : ℕ) : |probe s k| ≤ 1 := by
  change |if _ then _ else if _ then _ else _| ≤ (1 : ℝ); split_ifs <;> norm_num

private lemma probe_act (s : Finset ℕ) : act s (probe s) = selectionSwitches s := by
  have p (k : ℕ) (hk : k ∈ pos s) : probe s k = 1 := ite_eq_left hk
  have q (k : ℕ) (hk : k ∈ neg s) : probe s k = -1 := by
    have hn : k ∉ pos s := fun H ↦ (mem_sdiff.mp hk).2 (mem_sdiff.mp H).1
    change (if k ∈ pos s then 1 else if k ∈ neg s then -1 else 0 : ℝ) = -1
    rw [ite_eq_right hn, ite_eq_left hk]
  unfold act; rw [sum_congr rfl p, sum_congr rfl q]; simp [selectionSwitches]

private lemma probe_zero (f : C₀(ℕ, ℝ)) : OrderedHasSum (diff f) 0 := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [partial_diff, cocompact_eq_atTop] using zero_at_infty f

/-- **Exact amplification of a finite selection on series of sum zero.**
Among ordered real series with sum zero and all partial sums in $[-1,1]$, the greatest
absolute sum over a finite index set $S$ equals the number of adjacent membership switches
of $S$. This bound is attained, including for the empty selection.

Source: proved here. -/
theorem isGreatest_abs_selection (s : Finset ℕ) :
    IsGreatest {v : ℝ | ∃ a : ℕ → ℝ, OrderedHasSum a 0 ∧ (∀ n, |∑ k ∈ range n, a k| ≤ 1) ∧
      v = |∑ k ∈ s, a k|} (selectionSwitches s : ℝ) := by
  constructor
  · refine ⟨diff (probe s), probe_zero _, ?_, ?_⟩
    · intro n; cases n with
      | zero => simp
      | succ k =>
        change |ps (diff (probe s)) (k+1)| ≤ 1
        rw [partial_diff]; exact probe_bound s k
    · rw [summation, probe_act, abs_of_nonneg (Nat.cast_nonneg _)]
  · rintro v ⟨a,_,ha,rfl⟩
    let f (k : ℕ) := ps a (k+1)
    have hd (k : ℕ) : diff f k = a k := by
      cases k with
      | zero => simp [diff,prev,f,ps]
      | succ k => simp [diff,prev,f,ps,sum_range_succ]
    rw [← sum_congr rfl (fun k (_ : k ∈ s) ↦ hd k), summation]
    simpa only [mul_one, Real.norm_eq_abs] using bound s f (B := 1) (fun k _ ↦ ha (k+1))

private noncomputable def row (s : Finset ℕ) : C₀(ℕ, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
  ({ toFun := fun f ↦ act s f
     map_add' := fun f g ↦ by simp [act, sum_add_distrib]; abel
     map_smul' := fun c f ↦ by simp [act, mul_sum, mul_sub] } : C₀(ℕ, ℝ) →ₗ[ℝ] ℝ)
  (selectionSwitches s) (fun f ↦ bound s f (fun k _ ↦ f.toBCF.norm_coe_le_norm k))

private lemma switches_bdd (S : ℕ → Finset ℕ)
    (h : ∀ a, OrderedHasSum a 0 → ∃ C : ℝ, ∀ n, |∑ k ∈ S n, a k| ≤ C) :
    ∃ C : ℝ, ∀ n, (selectionSwitches (S n) : ℝ) ≤ C := by
  have H (f : C₀(ℕ, ℝ)) : ∃ C : ℝ, ∀ n, ‖row (S n) f‖ ≤ C := by
    obtain ⟨C,hC⟩ := h (diff f) (probe_zero f)
    refine ⟨C, fun n ↦ ?_⟩; change |act (S n) f| ≤ C
    rw [← summation]; exact hC n
  obtain ⟨C,hC⟩ := banach_steinhaus H
  refine ⟨C,fun n ↦ ?_⟩
  have hp : ‖probe (S n)‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr
    (probe_bound (S n))
  have hh := (row (S n)).le_opNorm (probe (S n))
  change |act _ _| ≤ _ at hh; rw [probe_act, abs_of_nonneg (Nat.cast_nonneg _)] at hh
  exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans (hC n))

/-- **Unboundedly many membership switches force divergence on one zero-sum series.**
Let $S_n$ be finite selections whose switch counts are unbounded. There is an ordered real
series of sum zero whose selected sums over the $S_n$ are unbounded in absolute value.

Source: proved here. -/
theorem exists_unbounded_selection_of_switches (S : ℕ → Finset ℕ)
    (hS : ¬ BddAbove (Set.range fun n ↦ (selectionSwitches (S n) : ℝ))) :
    ∃ a : ℕ → ℝ, OrderedHasSum a 0 ∧ ∀ C : ℝ, ∃ n, C < |∑ k ∈ S n, a k| := by
  by_contra! h
  obtain ⟨C,hC⟩ := switches_bdd S (fun a ha ↦ by simpa only [not_lt] using h a ha)
  exact hS ⟨C, fun _ ⟨n,hn⟩ ↦ hn ▸ hC n⟩

/-- **Bounded switching preserves ordered sums in every seminormed additive group.**
Suppose the finite selections $S_n$ eventually contain each fixed index and their switch
counts are uniformly bounded. If the ordinary partial sums converge to $L$, the selected
sums also converge to $L$. The selections need not be nested and completeness is not required.

Source: proved here. -/
theorem tendsto_selection_of_bounded_switches {G : Type*} [SeminormedAddCommGroup G]
    (S : ℕ → Finset ℕ) (hS : ∀ k, ∀ᶠ n in atTop, k ∈ S n) {C : ℝ}
    (hC : ∀ n, (selectionSwitches (S n) : ℝ) ≤ C) {a : ℕ → G} {L : G}
    (ha : Tendsto (fun n ↦ ∑ k ∈ range n, a k) atTop (𝓝 L)) :
    Tendsto (fun n ↦ ∑ k ∈ S n, a k) atTop (𝓝 L) := by
  let f (k : ℕ) := ps a (k+1) - L
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa [f] using ((tendsto_add_atTop_iff_nat 1).mpr ha).sub_const L
  have H (s : Finset ℕ) (hz : 0 ∈ s) : (∑ k ∈ s, a k) - L = act s f := by
    have hh (k : ℕ) : diff f k = a k - (if k = 0 then L else 0) := by
      cases k with
      | zero => simp [diff,prev,f,ps]
      | succ k => simp [diff,prev,f,ps,sum_range_succ]
    rw [← summation, sum_congr rfl (fun k _ ↦ hh k), sum_sub_distrib]
    simp [hz]
  apply Metric.tendsto_nhds.mpr; intro ε hε
  have hc : 0 ≤ C := (Nat.cast_nonneg _).trans (hC 0)
  let δ := ε / (C+1)
  have hd : 0 < δ := div_pos hε (by linarith)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hf δ hd
  have he := (range (N+1)).eventually_all.mpr (fun k _ ↦ hS k)
  filter_upwards [he,hS 0] with n hn h0
  rw [dist_eq_norm, H (S n) h0]
  have hh (k : ℕ) (hk : k ∈ pos (S n) ∨ k ∈ neg (S n)) : N ≤ k := by
    by_contra! hl
    have h₁ := hn k (mem_range.mpr (by omega))
    have h₂ : k ∈ before (S n) := mem_preimage.mpr (hn (k+1) (mem_range.mpr (by omega)))
    rcases hk with h | h
    · exact (mem_sdiff.mp h).2 h₂
    · exact (mem_sdiff.mp h).2 h₁
  calc _ ≤ selectionSwitches (S n) * δ := bound _ _ fun k hk ↦ by
           simpa only [dist_zero_right] using (hN k (hh k hk)).le
    _ ≤ C * δ := mul_le_mul_of_nonneg_right (hC n) hd.le
    _ < ε := by have H' : δ * (C+1) = ε := div_mul_cancel₀ _ (by linarith); nlinarith

/-- **Which finite selections preserve the sum of every convergent real series.**
For a sequence of finite index sets, all selected sums converge to the original ordered
sum for every convergent real series if and only if each fixed index is eventually selected
and the numbers of adjacent membership switches are uniformly bounded.

Source: proved here. -/
theorem universal_selection_iff (S : ℕ → Finset ℕ) :
    (∀ (a : ℕ → ℝ) (L : ℝ), OrderedHasSum a L → Tendsto (fun n ↦ ∑ k ∈ S n, a k) atTop (𝓝 L)) ↔
      (∀ k, ∀ᶠ n in atTop, k ∈ S n) ∧
        BddAbove (Set.range fun n ↦ (selectionSwitches (S n) : ℝ)) := by
  constructor
  · intro h; constructor
    · intro k
      let a (i : ℕ) : ℝ := if i = k then 1 else 0
      have hs (s : Finset ℕ) : ∑ i ∈ s, a i = if k ∈ s then 1 else 0 := by simp [a]
      have ha : OrderedHasSum a 1 := by
        apply tendsto_const_nhds.congr'; filter_upwards [eventually_gt_atTop k] with n hn
        simp [hs, hn]
      have H := (h a 1 ha).eventually_const_lt (by norm_num : (0 : ℝ) < 1)
      filter_upwards [H] with n hn; by_contra hk; simp [hs, hk] at hn
    · obtain ⟨C,hC⟩ := switches_bdd S (fun a ha ↦ by
        obtain ⟨C,hC⟩ := (h a 0 ha).abs.bddAbove_range
        exact ⟨C,fun n ↦ hC (Set.mem_range_self n)⟩)
      exact ⟨C,fun _ ⟨n,hn⟩ ↦ hn ▸ hC n⟩
  · rintro ⟨hs,C,hC⟩ a L ha
    exact tendsto_selection_of_bounded_switches S hs (fun n ↦ hC (Set.mem_range_self n)) ha

/-- **A criterion for a permutation to preserve every ordered real sum.**
A permutation of the nonnegative integers preserves the sum of every convergent real series
if and only if the images of its initial segments have uniformly bounded switch counts.

Source: proved here. -/
theorem universal_permutation_iff_switches (e : Equiv.Perm ℕ) :
    (∀ (a : ℕ → ℝ) (L : ℝ), OrderedHasSum a L → OrderedHasSum (a ∘ e) L) ↔
      BddAbove (Set.range fun n ↦ (selectionSwitches ((range n).map e.toEmbedding) : ℝ)) := by
  let S (n : ℕ) := (range n).map e.toEmbedding
  have hS (k : ℕ) : ∀ᶠ n in atTop, k ∈ S n := by
    filter_upwards [eventually_gt_atTop (e.symm k)] with n hn
    exact mem_map.mpr ⟨e.symm k, mem_range.mpr hn, e.apply_symm_apply k⟩
  have h (a : ℕ → ℝ) (n : ℕ) : ∑ k ∈ S n, a k = ∑ k ∈ range n, (a ∘ e) k := sum_map ..
  simpa only [h, OrderedHasSum, hS, true_and, forall_const] using universal_selection_iff S

end RealSeries
