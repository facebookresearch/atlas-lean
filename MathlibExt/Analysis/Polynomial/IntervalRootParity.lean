/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Instances.Real.Lemmas
import MathlibExt.Algebra.Polynomial.RuleOfSigns
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# Endpoint signs and the parity of real roots in an interval

Apply the parity part of Descartes' rule to translations at the two endpoints, then subtract
the two counts. All counts include multiplicities: a double root contributes two, not one.
-/

public section

open Set Filter Topology

namespace Polynomial

private theorem even_roots_above_iff {p : ℝ[X]} {x : ℝ} (hx : p.eval x ≠ 0) :
    Even (p.roots.countP (x < ·)) ↔ 0 < p.leadingCoeff * p.eval x := by
  classical
  have hp : p ≠ 0 := by rintro rfl; simp at hx
  have hq := even_roots_countP_pos_iff (P := taylor x p) (fun he ↦ hp ((taylor_eq_zero x p).mp he))
  have htc : (taylor x p).coeff 0 ≠ 0 := by rwa [taylor_coeff_zero]
  rw [leadingCoeff_taylor, trailingCoeff_eq_coeff_zero htc, taylor_coeff_zero] at hq
  have hroots : (taylor x p).roots = p.roots.map (fun z ↦ z - x) := by
    simpa [taylor_apply] using p.roots_comp_C_mul_X_add_C 1 x isUnit_one
  rw [hroots, Multiset.countP_map] at hq
  simpa only [sub_pos, Multiset.countP_eq_card_filter] using hq

private theorem count_split {p : ℝ[X]} {a b : ℝ} (hab : a < b) (hb : p.eval b ≠ 0) :
    p.roots.countP (a < ·) = p.roots.countP (fun r ↦ a < r ∧ r < b) + p.roots.countP (b < ·) := by
  classical
  have h := p.roots.countP_eq_countP_filter_add (a < ·) (· < b)
  simp only [Multiset.countP_filter] at h
  rw [h]
  congr 1
  apply Multiset.countP_congr rfl
  intro z hz
  have hzb : z ≠ b := by rintro rfl; exact hb (isRoot_of_mem_roots hz)
  exact propext ⟨fun h ↦ lt_of_le_of_ne (le_of_not_gt h.2) hzb.symm,
    fun h ↦ ⟨hab.trans h, h.not_gt⟩⟩

/-- **Parity of a polynomial's real roots between two nonroots.**
Let $a<b$ with $p(a)$ and $p(b)$ both nonzero. For a real polynomial $p$, the number of
roots in $(a,b)$ counted with multiplicity is odd exactly when $p(a)p(b)<0$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §3.3, Exercise 3.3.6, p. 136,
https://www.jirka.org/ra/, asks for two distinct roots under a sign and degree hypothesis.
The finite-interval parity criterion is derived here. -/
theorem odd_roots_countP_Ioo_iff {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0) :
    Odd (p.roots.countP (fun r ↦ a < r ∧ r < b)) ↔ p.eval a * p.eval b < 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at ha
  have hl := leadingCoeff_ne_zero.mpr hp
  have he := Nat.even_add (m := p.roots.countP (fun r ↦ a < r ∧ r < b))
    (n := p.roots.countP (b < ·))
  rw [← count_split hab hb, even_roots_above_iff ha, even_roots_above_iff hb] at he
  have hsign : ¬ (0 < p.leadingCoeff * p.eval a ↔ 0 < p.leadingCoeff * p.eval b) ↔
      p.eval a * p.eval b < 0 := by
    rcases lt_or_gt_of_ne hl with hl | hl <;> rcases lt_or_gt_of_ne ha with ha | ha <;>
      rcases lt_or_gt_of_ne hb with hb | hb <;>
      simp [mul_pos_iff, mul_neg_iff, hl, ha, hb, hl.not_gt, ha.not_gt, hb.not_gt]
  rw [← Nat.not_even_iff_odd, ← hsign]
  tauto

/-- **Opposite endpoint signs force an interior root of odd multiplicity.**
If a real polynomial has values of opposite signs at $a<b$, then it has a root of odd
multiplicity strictly between those endpoints.

Source: The root-existence question in Jiří Lebl, *Basic Analysis I*, v6.3, §3.3,
Exercise 3.3.6, p. 136, https://www.jirka.org/ra/, does not specify multiplicities. The
odd-multiplicity assertion on a sign-changing interval is derived here. -/
theorem exists_odd_rootMultiplicity_Ioo_of_mul_neg {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (h : p.eval a * p.eval b < 0) : ∃ r ∈ Ioo a b, p.IsRoot r ∧ Odd (p.rootMultiplicity r) := by
  classical
  have ha : p.eval a ≠ 0 := fun he ↦ by simp [he] at h
  have hb : p.eval b ≠ 0 := fun he ↦ by simp [he] at h
  have hc := (odd_roots_countP_Ioo_iff hab ha hb).mpr h
  let s := p.roots.filter (fun r ↦ a < r ∧ r < b)
  rw [Multiset.countP_eq_card_filter] at hc
  by_contra! hn
  have hs : Even s.card := by
    rw [← s.toFinset_sum_count_eq]
    apply Finset.even_sum
    intro r hr
    have hh := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr : r ∈ s)
    have he := hn r hh.2 (isRoot_of_mem_roots hh.1)
    simpa [s, Multiset.count_filter, hh.2, count_roots] using he
  exact (Nat.not_even_iff_odd.mpr hc) hs

/-- **Odd-multiplicity roots on both sides of a negative polynomial value.**
Let $p$ be a real polynomial of positive even degree and positive leading coefficient. If
$p(z)<0$, there are roots $l<z<r$, each of odd multiplicity. Neither root is required to be
simple.

Source: The monic case with $z=0$ and the conclusion of two distinct real roots is posed in
Jiří Lebl, *Basic Analysis I*, v6.3, §3.3, Exercise 3.3.6, p. 136, https://www.jirka.org/ra/.
The sidedness, multiplicity, general leading coefficient and choice of $z$ are derived here. -/
theorem exists_odd_roots_straddling_of_eval_neg {p : ℝ[X]} (hd : 0 < p.natDegree)
    (he : Even p.natDegree) (hl : 0 < p.leadingCoeff) {z : ℝ} (hz : p.eval z < 0) :
    ∃ l r : ℝ, l < z ∧ z < r ∧ p.IsRoot l ∧ Odd (p.rootMultiplicity l) ∧
      p.IsRoot r ∧ Odd (p.rootMultiplicity r) := by
  have hpos (q : ℝ[X]) (hdq : 0 < q.natDegree) (hlq : 0 < q.leadingCoeff) (w : ℝ) :
      ∃ t : ℝ, w < t ∧ 0 < q.eval t := by
    have ht := q.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp hdq) hlq.le
    exact ((eventually_gt_atTop w).and (ht.eventually_gt_atTop 0)).exists
  obtain ⟨b, hzb, hb⟩ := hpos p hd hl z
  have hd' : 0 < (p.comp (-X)).natDegree := by simpa [natDegree_comp] using hd
  have hl' : 0 < (p.comp (-X)).leadingCoeff := by
    rw [leadingCoeff_comp (by simp : (-X : ℝ[X]).natDegree ≠ 0)]
    simpa [he.neg_one_pow] using hl
  obtain ⟨t, htz, ht⟩ := hpos _ hd' hl' (-z)
  have ha : 0 < p.eval (-t) := by simpa using ht
  obtain ⟨l, hli, hpl, hol⟩ := exists_odd_rootMultiplicity_Ioo_of_mul_neg
    (show -t < z by linarith) (mul_neg_of_pos_of_neg ha hz)
  obtain ⟨r, hri, hpr, hor⟩ := exists_odd_rootMultiplicity_Ioo_of_mul_neg hzb
    (mul_neg_of_neg_of_pos hz hb)
  exact ⟨l, r, hli.2, hri.1, hpl, hol, hpr, hor⟩

end Polynomial
