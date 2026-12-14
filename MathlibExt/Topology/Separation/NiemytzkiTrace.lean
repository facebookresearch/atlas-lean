/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Separation.NiemytzkiPlane
public import MathlibExt.Topology.BaireOneContinuityPoints
import Mathlib.Tactic

/-! # Real boundary traces on the Niemytzki plane -/

public noncomputable section

open Filter Set Topology TopologicalSpace
open scoped BigOperators

namespace Niemytzki

local notation "H" => ℝ × Ioi (0 : ℝ)
local notation "P" => WithTopology (ℝ ⊕ H) topology
local notation "mark" => (fun a : ℝ ↦ WithTopology.toTopology topology (Sum.inl a))
local notation "up" => (fun z : H ↦ WithTopology.toTopology topology (Sum.inr z))

-- The drop between consecutive cutoffs is the mass assigned to one approximant.
private def cutoff (d : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, h => min (cutoff d n h) (max 0 (2 - h / d (n + 1)))

private lemma cut_cont (d : ℕ → ℝ) (n : ℕ) : Continuous (cutoff d n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact ih.min (continuous_const.max (continuous_const.sub (continuous_id.div_const _)))

private lemma cut_nn (d : ℕ → ℝ) (n : ℕ) (h : ℝ) : 0 ≤ cutoff d n h := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact le_min ih (le_max_left ..)

private lemma cut_anti (d : ℕ → ℝ) (h : ℝ) : Antitone (fun n ↦ cutoff d n h) :=
  antitone_nat_of_succ_le fun _ ↦ min_le_left ..

private lemma cut_one (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (n : ℕ) :
    ∃ r > 0, ∀ h ≤ r, cutoff d n h = 1 := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨r, rp, one⟩ := ih
    refine ⟨min r (d (n + 1)), lt_min rp (hd _), fun h le ↦ ?_⟩
    rw [cutoff, one h (le.trans (min_le_left ..)), min_eq_left]
    apply le_trans _ (le_max_right ..); have := (div_le_one (hd _)).mpr (le.trans (min_le_right ..))
    linarith

private lemma cut_zero (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) {h : ℝ} {n : ℕ}
    (lo : 2 * d (n + 1) ≤ h) : cutoff d (n + 1) h = 0 := by
  have le := (le_div_iff₀ (hd _)).mpr lo
  rw [cutoff, max_eq_left (by linarith), min_eq_right (cut_nn ..)]

private lemma truncates (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (bound : ∀ n, d n ≤ 1 / (n + 1 : ℝ))
    {h : ℝ} (pos : 0 < h) : ∃ N : ℕ, ∀ y ≥ h, ∀ n ≥ N, cutoff d n y = 0 := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos pos)
  refine ⟨k + 1, fun y hy n hn ↦ (cut_nn ..).antisymm' ?_⟩
  apply (cut_anti d y hn).trans
  change cutoff d (k + 1) y ≤ 0
  apply le_of_eq (cut_zero d hd ?_); have b := bound (k + 1)
  have le : 1 / ((k + 1 : ℕ) + 1 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by gcongr; norm_num
  linarith

private lemma extend_seq (u : ℕ → ℝ → ℝ) (cu : ∀ n, Continuous (u n)) (g : ℝ → ℝ)
    (lim : ∀ a, Tendsto (fun n ↦ u n a) atTop (𝓝 (g a))) :
    ∃ F : C(P, ℝ), ∀ a, F (mark a) = g a := by
  classical
  let box (n : ℕ) := Icc (-(n : ℝ) - 2) (n + 2)
  let err (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ep (n) : 0 < err n := by dsimp [err]; positivity
  have uc (n) : UniformContinuousOn (u n) (box n) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (cu n).continuousOn
  choose μ hp near using fun n ↦ Metric.uniformContinuousOn_iff.mp (uc n)
    (err n) (ep n)
  -- At heights below twice this scale the horizontal error in the nth box is controlled.
  let d (n : ℕ) := min (err n) ((μ n) ^ 2 / 4)
  have dp (n) : 0 < d n := lt_min (ep n) (by have := hp n; positivity)
  have db (n) : d n ≤ 1 / ((n : ℝ) + 1) := min_le_left ..
  let w (n : ℕ) (y : ℝ) := cutoff d n y - cutoff d (n + 1) y
  have wn (n y) : 0 ≤ w n y := sub_nonneg.mpr (cut_anti d y (Nat.le_succ n))
  have total (N : ℕ) (y : ℝ) : ∑ n ∈ Finset.range N, w n y = 1 - cutoff d N y := by
    induction N with
    | zero => simp [cutoff]
    | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp [w]; ring
  let v (z : H) := ∑' n, w n z.2.val * u n z.1
  have cut {N : ℕ} {z : H} (h : ∀ n ≥ N, cutoff d n z.2.val = 0) :
      v z = ∑ n ∈ Finset.range N, w n z.2.val * u n z.1 := by
    apply tsum_eq_sum; intro n hn
    have le := Nat.le_of_not_gt (fun lt ↦ hn (Finset.mem_range.mpr lt))
    simp [w, h _ le, h _ (le.trans (Nat.le_succ _))]
  have height : Continuous (fun z : H ↦ z.2.val) := continuous_subtype_val.comp continuous_snd
  have cv : Continuous v := continuous_iff_continuousAt.mpr (fun z ↦ by
    obtain ⟨N, hn⟩ := truncates d dp db (half_pos z.2.prop)
    have cont : Continuous (fun t : H ↦ ∑ n ∈ Finset.range N, w n t.2.val * u n t.1) :=
      continuous_finsetSum _ fun n _ ↦ (((cut_cont d n).sub (cut_cont d (n + 1))).comp height).mul
        ((cu n).comp continuous_fst)
    apply cont.continuousAt.congr_of_eventuallyEq; filter_upwards
      [height.continuousAt.eventually (lt_mem_nhds (half_lt_self z.2.prop))] with y hy
    exact cut (hn _ hy.le))
  -- On a sufficiently small disc, all nonzero weights have large index. Each
  -- such term is close to its value at a, which is already close to the boundary target.
  let F (p : P) := Sum.elim g v p.ofTopology
  refine ⟨⟨F, (continuous_iff _).mpr ⟨cv, ?_⟩⟩, fun _ ↦ rfl⟩
  intro a ε pos
  obtain ⟨i, hi⟩ := Metric.tendsto_atTop.mp (lim a) (ε / 3) (by positivity)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt |a|
  let N := max (max i j) (k + 1)
  obtain ⟨r, rp, flat⟩ := cut_one d dp N
  refine ⟨min 1 r, lt_min zero_lt_one rp, fun z hz ↦ ?_⟩
  change (z.1 - a) ^ 2 + z.2.val ^ 2 < min 1 r * z.2.val at hz
  have y : 0 < z.2.val := z.2.prop
  have yr : z.2.val < min 1 r := by
    by_contra! bad; nlinarith [mul_le_mul_of_nonneg_right bad y.le, sq_nonneg (z.1 - a)]
  have dist2 : (z.1 - a) ^ 2 < z.2.val := by
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 r) y.le, sq_nonneg z.2.val]
  have one := flat _ (yr.le.trans (min_le_right ..))
  obtain ⟨M, hm⟩ := truncates d dp db y
  have sum1 := total M z.2.val; rw [hm _ le_rfl _ le_rfl, sub_zero] at sum1
  have point (n : ℕ) (nz : w n z.2.val ≠ 0) : dist (u n z.1) (g a) ≤ 2 * (ε / 3) := by
    have big : N ≤ n := by
      by_contra! small
      have eq (m : ℕ) (le : m ≤ N) : cutoff d m z.2.val = 1 :=
        le_antisymm (cut_anti d _ (Nat.zero_le m)) (one ▸ cut_anti d _ le)
      exact nz (by simp [w, eq n small.le, eq _ small])
    have ik : i ≤ n := ((le_max_left i j).trans (le_max_left ..)).trans big
    have jk : j ≤ n := ((le_max_right i j).trans (le_max_left ..)).trans big
    have kn : k + 1 ≤ n := (le_max_right ..).trans big
    have sm : z.2.val < 2 * d n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      by_contra! he; have zc := cut_zero d dp he
      have next := (cut_anti d z.2.val (Nat.le_succ (m + 1))).trans_eq zc
      exact nz (by simp [w, zc, next.antisymm (cut_nn ..)])
    have delta := min_le_right (err n) ((μ n) ^ 2 / 4)
    have dn : dist z.1 a < μ n := by rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith [hp n]
    have bound : |z.1 - a| < 1 := by rw [abs_lt]; constructor <;> nlinarith [min_le_left 1 r]
    have an : |a| < (n : ℝ) := hk.trans_le (by exact_mod_cast (show k ≤ n by omega))
    have ab := abs_lt.mp an; have zb := abs_lt.mp bound
    have zbox : z.1 ∈ box n := ⟨by linarith, by linarith⟩
    have abox : a ∈ box n := ⟨by linarith, by linarith⟩
    have close := near n _ zbox _ abox dn
    have small : err n ≤ err j := by dsimp [err]; gcongr
    rw [two_mul]
    apply (dist_triangle _ (u n a) _).trans
    exact (add_le_add (close.le.trans (small.trans hj.le)) (hi n ik).le)
  change dist (v z) (g a) < ε
  rw [cut (hm _ le_rfl), Real.dist_eq]
  have eq : (∑ n ∈ Finset.range M, w n z.2.val * u n z.1) - g a =
      ∑ n ∈ Finset.range M, w n z.2.val * (u n z.1 - g a) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum1, one_mul]
  rw [eq]; apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs ..)
  calc
    _ ≤ ∑ n ∈ Finset.range M, w n z.2.val * (2 * (ε / 3)) := by
      apply Finset.sum_le_sum; intro n _; rw [abs_mul, abs_of_nonneg (wn ..)]
      by_cases h : w n z.2.val = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (point n h) (wn ..)
    _ < ε := by rw [← Finset.sum_mul, sum1, one_mul]; linarith

/-- **Exactly the Baire-one functions occur as boundary traces.**

A real function on the boundary line of the Niemytzki plane extends to a continuous
real function on the entire plane if and only if it is of Baire class one for the ordinary
real-line topology: a pointwise limit of a sequence of ordinarily continuous functions.

Source: Boundary-trace characterization derived here. W. Bielas,
[*On some modifications of the Niemytzki plane*](https://arxiv.org/abs/2506.01707), abstract
only, for tangent-disc terminology, not the extension assertion. -/
theorem trace_iff (g : ℝ → ℝ) : (∃ F : C(P, ℝ), ∀ a, F (mark a) = g a) ↔ IsBaireOne g := by
  constructor
  · rintro ⟨F, eq⟩
    obtain ⟨ci, cb⟩ := (continuous_iff _).mp F.continuous
    let y (n : ℕ) : Ioi (0 : ℝ) := ⟨1 / ((n : ℝ) + 1), show (0 : ℝ) < _ by positivity⟩
    refine ⟨fun n a ↦ F (up (a, y n)), fun n ↦ ci.comp (continuous_id.prodMk continuous_const), ?_⟩
    intro a; apply Metric.tendsto_atTop.mpr; intro ε pos
    obtain ⟨r, rp, small⟩ := cb a ε pos; obtain ⟨k, hk⟩ := exists_nat_one_div_lt rp
    refine ⟨k, fun n kn ↦ ?_⟩; rw [← eq]; apply small
    change (a - a) ^ 2 + (y n).val ^ 2 < r * (y n).val
    have le : (y n).val ≤ (y k).val := by dsimp [y]; gcongr
    have lt : (y n).val < r := le.trans_lt hk
    nlinarith [(y n).prop, mul_pos (y n).prop (sub_pos.mpr lt)]
  · rintro ⟨u, cu, lim⟩; exact extend_seq u cu g lim

end Niemytzki
