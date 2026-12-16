/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryRelativeEntropyBinaryRelativeEntropySpec
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder
import MathlibExt.InformationTheory.Pinsker

/-!
# Three-point inequality for binary relative entropy

The ordered three-point comparison and its quadratic refinement use the extended-real divergence.
-/

public section

open scoped ENNReal unitInterval

namespace MathlibExt.InformationTheory

/-- **Three-point inequality for the binary relative entropy.** Let $d$ be the binary relative
entropy of Lattimore and Szepesvári: for $a, b \in [0, 1]$,
$d(a, b) = a \log(a/b) + (1 - a) \log((1 - a)/(1 - b))$ in nats, with values in
$(-\infty, \infty]$ and the limiting values at the endpoints ($0 \log(0/b) = 0$, and
$a \log(a/0) = \infty$ for $a > 0$). Let $p, q, r \in [0, 1]$ and $\varepsilon \in \mathbb{R}$
with $r = q - \varepsilon$, $p \le r \le q$ and $d(p, q) < \infty$. Then
$d(p, q - \varepsilon) \le d(p, q) - d(q - \varepsilon, q) \le d(p, q) - 2 \varepsilon^2$,
with the differences taken in the extended reals.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
DOI 10.1017/9781108571401, https://tor-lattimore.com/downloads/book/book.pdf,
Definition 10.1, authors’ online edition, p. 133, and Lemma 10.2(c), authors’ online edition,
p. 134 (states both inequalities for $p, q, \varepsilon \in [0, 1]$ with
$p \le q - \varepsilon \le q$); proved here under the additional hypothesis $d(p, q) < \infty$. -/
theorem ereal_binaryRelativeEntropy_three_point {p q r : unitInterval} {ε : ℝ}
    (hr : (r : ℝ) = q - ε) (hpr : p ≤ r) (hrq : r ≤ q)
    (hfin : _root_.InformationTheory.binaryRelativeEntropy p q < ⊤) :
    _root_.InformationTheory.binaryRelativeEntropy p r ≤
        _root_.InformationTheory.binaryRelativeEntropy p q -
          _root_.InformationTheory.binaryRelativeEntropy r q ∧
      _root_.InformationTheory.binaryRelativeEntropy p q -
          _root_.InformationTheory.binaryRelativeEntropy r q ≤
        _root_.InformationTheory.binaryRelativeEntropy p q - ((2 * ε ^ 2 : ℝ) : EReal) := by
  rw [ereal_binaryRelativeEntropy_eq_coe] at hfin
  rw [ereal_binaryRelativeEntropy_eq_coe p r, ereal_binaryRelativeEntropy_eq_coe p q,
    ereal_binaryRelativeEntropy_eq_coe r q]
  have hpq : binaryRelativeEntropy p q ≠ ∞ := fun h => by
    rw [h, EReal.coe_ennreal_top] at hfin
    exact lt_irrefl _ hfin
  have h3 := binaryRelativeEntropy_add_le_of_le_of_le hpr hrq
  have hpr' : binaryRelativeEntropy p r ≠ ∞ := ne_top_of_le_ne_top hpq (le_self_add.trans h3)
  have hrq' : binaryRelativeEntropy r q ≠ ∞ := ne_top_of_le_ne_top hpq (le_add_self.trans h3)
  have hreal : (binaryRelativeEntropy p r).toReal + (binaryRelativeEntropy r q).toReal ≤
      (binaryRelativeEntropy p q).toReal := by
    rw [← ENNReal.toReal_add hpr' hrq']
    exact ENNReal.toReal_mono hpq h3
  have hpin : 2 * ε ^ 2 ≤ (binaryRelativeEntropy r q).toReal := by
    rcases hrq.eq_or_lt with h | h
    · have hε : ε = 0 := by
        have h' := congrArg Subtype.val h
        linarith
      rw [hε, h, (binaryRelativeEntropy_eq_zero_iff q q).2 rfl]
      simp
    · have hq0 : q ≠ 0 := (unitInterval.nonneg'.trans_lt h).ne'
      have hq1 : q ≠ 1 := by
        rintro rfl
        have hp1 : p = 1 := by
          by_contra hp1
          exact hpq ((binaryRelativeEntropy_eq_top_iff p 1).2 (.inr ⟨rfl, hp1⟩))
        exact h.ne (le_antisymm unitInterval.le_one' (hp1 ▸ hpr))
      have hpk := Pinsker.binary_pinsker_of_mem_Icc r.2.1 r.2.2
        (unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 hq0))
        (unitInterval.coe_lt_one.2 (unitInterval.lt_one_iff_ne_one.2 hq1))
      have hsq : ε ^ 2 = ((r : ℝ) - q) ^ 2 := by
        rw [hr]
        ring
      rw [binaryRelativeEntropy_eq_ofReal r q (fun h => absurd h hq0) (fun h => absurd h hq1),
        ENNReal.toReal_ofReal ((mul_nonneg zero_le_two (sq_nonneg _)).trans hpk), hsq]
      exact hpk
  rw [← EReal.coe_ennreal_toReal hpr', ← EReal.coe_ennreal_toReal hpq,
    ← EReal.coe_ennreal_toReal hrq', ← EReal.coe_sub, ← EReal.coe_sub]
  exact ⟨EReal.coe_le_coe_iff.2 (by linarith), EReal.coe_le_coe_iff.2 (by linarith)⟩

end MathlibExt.InformationTheory
