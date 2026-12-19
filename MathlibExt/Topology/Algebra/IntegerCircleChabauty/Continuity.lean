/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IntegerCircleChabauty.Divisors
import Mathlib.Tactic

/-!
# Continuity and the single-valued part of the two graphs
-/

public noncomputable section

open Set Function Filter Topology
open scoped OnePoint Topology
namespace Topology.IntegerCircleChabauty

local notation "L" => OnePoint ℕ

private lemma two_fixed (op : ℕ → ℕ → ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (codeOp op) (label a, label b) := by
  let p := (label a, label b)
  have h₁ : Tendsto (fun q : L × L => label (label.symm q.1)) (𝓝 p) (𝓝 (label a)) := by
    simpa [p] using (continuous_fst.continuousAt : ContinuousAt Prod.fst p).tendsto
  have h₂ : Tendsto (fun q : L × L => label (label.symm q.2)) (𝓝 p) (𝓝 (label b)) := by
    simpa [p] using (continuous_snd.continuousAt : ContinuousAt Prod.snd p).tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [(pos_limit ha).mp h₁, (pos_limit hb).mp h₂] with q x y
  simp [codeOp, x, y]

private lemma lcm_tip (swap : Bool) (b : ℕ) :
    ContinuousAt (codeOp Nat.lcm) (if swap then (label b, label 0) else (label 0, label b)) := by
  have aux (p : L × L) (a : L × L → ℕ) (b : L × L → ℕ)
      (lim : Tendsto (fun q => label (a q)) (𝓝 p) (𝓝 (label 0))) :
      Tendsto (fun q => label ((a q).lcm (b q))) (𝓝 p) (𝓝 (label 0)) := by
    apply zero_limit.mpr; intro B; filter_upwards [zero_limit.mp lim B] with q h
    by_cases z : (a q).lcm (b q) = 0
    · exact Or.inl z
    · refine Or.inr ((h.resolve_left (fun e => z (by simp [e]))).trans ?_)
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero z) (Nat.dvd_lcm_left ..)
  cases swap
  · simp only [Bool.false_eq_true, ite_false]; rw [ContinuousAt, code_read, Nat.lcm_zero_left]
    apply aux _ (fun q => label.symm q.1) (fun q => label.symm q.2)
    simpa using (continuous_fst.continuousAt (x := (label 0, label b))).tendsto
  · simp only [ite_true]; rw [ContinuousAt, code_read, Nat.lcm_zero_right]
    have lim := aux (label b, label 0) (fun q => label.symm q.2) (fun q => label.symm q.1)
      (by simpa using (continuous_snd.continuousAt (x := (label b, label 0))).tendsto)
    change Tendsto (fun q : L × L => label ((label.symm q.1).lcm (label.symm q.2))) _ _
    simpa only [Nat.lcm_comm] using lim

lemma lcm_cont : Continuous (codeOp Nat.lcm) := by
  apply continuous_iff_continuousAt.mpr; rintro ⟨p, q⟩; obtain ⟨a, rfl⟩ := label.surjective p
  obtain ⟨b, rfl⟩ := label.surjective q; cases a with
  | zero => exact lcm_tip false b
  | succ a => cases b with
    | zero => exact lcm_tip true _
    | succ b => exact two_fixed _ (Nat.succ_pos _) (Nat.succ_pos _)

private lemma forced {op : ℕ → ℕ → ℕ} {a b c : ℕ}
    (h : ContinuousAt (codeOp op) (label a, label b)) (r : Realized op a b c) : c = op a b := by
  obtain ⟨s, t, _, hs, ht, hc⟩ := r
  have lim := h.tendsto.comp (hs.prodMk_nhds ht)
  apply label.injective; apply tendsto_nhds_unique hc
  simpa only [Function.comp_def, code_read] using lim

private lemma candidates (a : ℕ) : ∃ s : ℕ → ℕ, (∀ k, 0 < s k) ∧
    Tendsto (fun k => label (s k)) atTop (𝓝 (label a)) := by
  cases a with
  | zero => exact ⟨fun k => k+1, Nat.succ_pos, escape (fun k => Nat.le_succ k)⟩
  | succ a => exact ⟨fun _ => a+1, fun _ => Nat.succ_pos _, tendsto_const_nhds⟩

/-- **Least common multiple extends continuously with a unique graph value at every pair.**
On the positive indices with a cofinite extra point, using zero as that extra label makes
least common multiple continuous. The closure of its positive-input graph is single-valued:
its value is the usual lcm at positive labels and the extra point if either input is extra.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′3x, 28.Qx, printed p. 153, for context on the circle as a quotient group only.
The statement here is derived. -/
theorem lcm_graph : Continuous (codeOp Nat.lcm) ∧ ∀ a b c,
    ((label a, label b), label c) ∈ closure (finiteGraph Nat.lcm) ↔ c = a.lcm b := by
  refine ⟨lcm_cont, ?_⟩; intro a b c; rw [graph_iff]; refine ⟨forced lcm_cont.continuousAt, ?_⟩
  rintro rfl; obtain ⟨s, hs, ls⟩ := candidates a; obtain ⟨t, ht, lt⟩ := candidates b
  refine ⟨s, t, fun k => ⟨hs k, ht k⟩, ls, lt, ?_⟩
  simpa only [Function.comp_def, code_read] using
    lcm_cont.continuousAt.tendsto.comp (ls.prodMk_nhds lt)

private lemma at_unit (b : ℕ) : ContinuousAt (codeOp Nat.gcd) (label 1, label b) := by
  have lim : Tendsto (fun q : L × L => label (label.symm q.1))
      (𝓝 (label 1, label b)) (𝓝 (label 1)) := by
    simpa using (continuous_fst.continuousAt (x := (label 1, label b))).tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [(pos_limit one_pos).mp lim] with q h
  simp [codeOp, h]

/-- **Gcd is continuous at a boundary pair precisely when the other label is one.**
Gcd on the compactified positive integers, with the usual convention that zero is the extra
label, is continuous at every pair of positive labels. At a pair with an extra input it is
continuous exactly when one of the inputs is label one.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′3x, 28.Qx, printed p. 153, for context on the circle as a quotient group only.
The statement here is derived. -/
theorem gcd_locus (a b : ℕ) : ContinuousAt (codeOp Nat.gcd) (label a, label b) ↔
    (0 < a ∧ 0 < b) ∨ a = 1 ∨ b = 1 := by
  constructor
  · intro h; by_cases za : a = 0 <;> by_cases zb : b = 0
    · subst a; subst b
      have bad := forced h ((gcd_fibers 0 0 1).2.mpr (by simp [permitted])); simp at bad
    · subst a
      have unit := forced h ((gcd_fibers 0 b 1).2.mpr (by simp [permitted]))
      right; right; simpa using unit.symm
    · subst b
      have unit := forced h ((gcd_fibers a 0 1).2.mpr (by simp [permitted, za]))
      right; left; simpa using unit.symm
    · exact Or.inl ⟨Nat.pos_of_ne_zero za, Nat.pos_of_ne_zero zb⟩
  · rintro (⟨ha, hb⟩ | rfl | rfl)
    · exact two_fixed _ ha hb
    · exact at_unit b
    · have lim : Tendsto (fun q : L × L => label (label.symm q.2))
          (𝓝 (label a, label 1)) (𝓝 (label 1)) := by
        simpa using (continuous_snd.continuousAt (x := (label a, label 1))).tendsto
      apply tendsto_const_nhds.congr'
      filter_upwards [(pos_limit one_pos).mp lim] with q h; simp [codeOp, h]

end Topology.IntegerCircleChabauty
