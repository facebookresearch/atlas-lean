/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Roots of a secular equation with positive residues -/

public section

open Finset Set

namespace Real

/-- **A unique secular root in each gap between poles.** Let $S$ be a finite set of real numbers,
with $w(p)>0$ for every $p\in S$. Suppose $a<b$ belong to $S$ and no element of $S$ lies between
them. For every real $t$ there is exactly one $x\in(a,b)$ such that
$\sum_{p\in S}w(p)/(x-p)=t$.

Source: proved here. -/
theorem existsUnique_secular_root (S : Finset ℝ) (w : ℝ → ℝ) (hw : ∀ p ∈ S, 0 < w p)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (hgap : ∀ p ∈ S, p ≤ a ∨ b ≤ p)
    (t : ℝ) : ∃! x, x ∈ Ioo a b ∧ ∑ p ∈ S, w p / (x - p) = t := by
  classical
  let R := (S.erase a).erase b
  have hb' : b ∈ S.erase a := mem_erase.mpr ⟨hab.ne', hb⟩
  have hR (p : ℝ) (hp : p ∈ R) : p < a ∨ b < p := by
    obtain ⟨hpb, hp'⟩ := mem_erase.mp hp
    obtain ⟨hpa, hS⟩ := mem_erase.mp hp'
    exact (hgap p hS).imp (fun h => lt_of_le_of_ne h hpa) (fun h => lt_of_le_of_ne h hpb.symm)
  -- Clear the two endpoint poles. The remaining fractions are continuous on the closed gap.
  let g (x : ℝ) := w a * (b - x) - w b * (x - a) +
    (x - a) * (b - x) * ((∑ p ∈ R, w p / (x - p)) - t)
  have hg : ContinuousOn g (Icc a b) := by
    have hc : ContinuousOn (fun x => ∑ p ∈ R, w p / (x - p)) (Icc a b) := by
      apply continuousOn_finsetSum; intro p hp
      apply continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      intro x hx; rcases hR p hp with h | h
      · exact sub_ne_zero.mpr (h.trans_le hx.1).ne'
      · exact sub_ne_zero.mpr (hx.2.trans_lt h).ne
    exact ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).add
      (((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)).mul
        (hc.sub continuousOn_const))
  have hga : 0 < g a := by simpa [g] using mul_pos (hw a ha) (sub_pos.mpr hab)
  have hgb : g b < 0 := by simpa [g] using mul_pos (hw b hb) (sub_pos.mpr hab)
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo' hab.le hg (show 0 ∈ Ioo (g b) (g a) from ⟨hgb, hga⟩)
  have hx₁ : x - a ≠ 0 := sub_ne_zero.mpr hx.1.ne'
  have hx₂ : x - b ≠ 0 := sub_ne_zero.mpr hx.2.ne
  have hr : ∑ p ∈ S, w p / (x - p) = t := by
    rw [← sum_erase_add _ _ ha, ← sum_erase_add _ _ hb']
    change (∑ p ∈ R, w p / (x - p)) + w b / (x - b) + w a / (x - a) = t
    field_simp [hx₁, hx₂]; dsimp only [g] at he; linear_combination -he
  refine ⟨x, ⟨hx, hr⟩, fun y ⟨hy, hy'⟩ => ?_⟩
  have hm : StrictAntiOn (fun u => ∑ p ∈ S, w p / (u - p)) (Ioo a b) := by
    intro u hu v hv huv
    apply sum_lt_sum_of_nonempty ⟨a, ha⟩; intro p hp
    rw [div_eq_mul_one_div (w p) (v - p), div_eq_mul_one_div (w p) (u - p)]
    apply mul_lt_mul_of_pos_left _ (hw p hp)
    rcases hgap p hp with h | h
    · exact one_div_lt_one_div_of_lt (sub_pos.mpr (h.trans_lt hu.1)) (sub_lt_sub_right huv _)
    · exact one_div_lt_one_div_of_neg_of_lt (sub_neg.mpr (hv.2.trans_le h)) (sub_lt_sub_right huv _)
  exact hm.injOn hy hx (hy'.trans hr.symm)

variable {ι : Type*} {s : Finset ι} {p q w : ι → ℝ} {x y : ℝ}

/-- **Displacement of a secular root as a weighted mean of pole shifts.** Let $s$ be a nonempty
finite index set with real pole locations $p_i,q_i$ and positive real weights $w_i$.
Suppose $\sum_i w_i/(x-p_i)=\sum_i w_i/(y-q_i)$, with $(x-p_i)(y-q_i)>0$ for each $i$.
Putting $v_i=w_i/((x-p_i)(y-q_i))$, the displacement $y-x$ equals
$\sum_i v_i(q_i-p_i)/\sum_i v_i$.

Source: proved here. -/
theorem secular_root_displacement (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i)
    (hside : ∀ i ∈ s, 0 < (x - p i) * (y - q i))
    (h : ∑ i ∈ s, w i / (x - p i) = ∑ i ∈ s, w i / (y - q i)) :
    let v (i : ι) := w i / ((x - p i) * (y - q i))
    y - x = (∑ i ∈ s, v i * (q i - p i)) / ∑ i ∈ s, v i := by
  intro v
  have hv (i : ι) (hi : i ∈ s) : 0 < v i := div_pos (hw i hi) (hside i hi)
  apply (eq_div_iff (sum_pos hv hs).ne').mpr
  rw [mul_sum, ← sub_eq_zero, ← sum_sub_distrib]
  rw [← sub_eq_zero, ← sum_sub_distrib] at h
  calc
    _ = ∑ i ∈ s, (w i / (x - p i) - w i / (y - q i)) := by
      apply sum_congr rfl; intro i hi
      have hn := (hside i hi).ne'
      have hp := left_ne_zero_of_mul hn
      have hq := right_ne_zero_of_mul hn
      dsimp [v]; field_simp [hp, hq]; ring
    _ = 0 := h

/-- **Sharp upper bound for the displacement of a secular root.** Consider two finite nonempty
indexed pole configurations $p_i,q_i$ and unchanged weights $w_i>0$. Let $x,y$ solve the same
secular level equation $\sum_i w_i/(x-p_i)=\sum_i w_i/(y-q_i)$ and suppose
$(x-p_i)(y-q_i)>0$ for every $i$. If every pole moves by at most $B$ to the right, then
$y-x\le B$, with equality exactly when $q_i-p_i=B$ for every $i$.

Source: proved here. -/
theorem secular_root_displacement_le (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i)
    (hside : ∀ i ∈ s, 0 < (x - p i) * (y - q i))
    (h : ∑ i ∈ s, w i / (x - p i) = ∑ i ∈ s, w i / (y - q i))
    {B : ℝ} (hB : ∀ i ∈ s, q i - p i ≤ B) :
    y - x ≤ B ∧ (y - x = B ↔ ∀ i ∈ s, q i - p i = B) := by
  let v (i : ι) := w i / ((x - p i) * (y - q i))
  have hv (i : ι) (hi : i ∈ s) : 0 < v i := div_pos (hw i hi) (hside i hi)
  have ht := sum_pos hv hs
  have he := secular_root_displacement hs hw hside h
  change y - x = (∑ i ∈ s, v i * (q i - p i)) / (∑ i ∈ s, v i) at he
  rw [he, div_le_iff₀ ht, div_eq_iff ht.ne', mul_sum]
  have hle i (hi : i ∈ s) : v i * (q i - p i) ≤ B * v i := by
    rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hB i hi) (hv i hi).le
  refine ⟨sum_le_sum hle, ?_⟩
  rw [sum_eq_sum_iff_of_le hle]; apply forall₂_congr; intro i hi
  rw [mul_comm B, mul_right_inj' (hv i hi).ne']

end Real
