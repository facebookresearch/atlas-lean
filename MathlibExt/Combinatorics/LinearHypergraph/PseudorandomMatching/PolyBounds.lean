/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Polynomial
import Mathlib.Tactic.Linarith

/-!
# Bounds on the expected partial derivatives of linear and quadratic coin polynomials

The Kim–Vu inequality `kimVu_two` asks for an upper bound on every expected partial derivative
of a polynomial in coins. For polynomials whose terms are single coins or pairs of distinct
coins this file reduces that bound to sums over the terms containing a given coin or a given
pair of coins, and packages the resulting tail bound in the form used by the nibble for the
sparsified pseudorandom matching result (Corollary 4.3 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618).

## Main results

* `ieffect_singleton_le`: the bound for terms that are single coins.
* `ieffect_pair_le`: the bound for terms that are pairs of distinct coins.
* `kv_threshold_le`: arithmetic turning the Kim–Vu threshold into a prescribed deviation.
* `kimVu_tail`: $P(|Y - E Y| > t) \le C \exp(-\lambda + \log |\alpha|)$ under explicit
  conditions on `t` and `λ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

variable {α : Type*} [DecidableEq α] {ι : Type*}

theorem sum_union_le_of_nonneg [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s ∪ t, 0 ≤ f i) : ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  have h := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ i ∈ s ∩ t, f i :=
    sum_nonneg fun i hi => hf i (mem_union_left _ (mem_inter.1 hi).1)
  linarith

-- **Partial derivatives of a linear polynomial.** If the terms are single coins `a j` with weights
-- `w j ≥ 0`, and the weights of the terms at each coin sum to at most `b ≥ 0`, then every expected
-- partial derivative with respect to a nonempty set of coins is at most `b`.
theorem ieffect_singleton_le (p : α → I) (J : Finset ι) (a : ι → α) (w : ι → ℝ)
    (hw : ∀ j ∈ J, 0 ≤ w j) {b : ℝ} (hb : ∀ x, ∑ j ∈ J with a j = x, w j ≤ b)
    {A : Finset α} (hA : A.Nonempty) : ieffect p J (fun j => {a j}) w A ≤ b := by
  obtain ⟨x, hx⟩ := hA
  unfold ieffect
  calc ∑ j ∈ J with A ⊆ {a j}, w j * ∏ i ∈ {a j} \ A, (p i : ℝ)
      = ∑ j ∈ J with A ⊆ {a j}, w j := by
        refine sum_congr rfl fun j hj => ?_
        have hAj : A = {a j} :=
          (subset_singleton_iff.1 (mem_filter.1 hj).2).resolve_left (ne_empty_of_mem hx)
        rw [hAj, sdiff_self, bot_eq_empty, prod_empty, mul_one]
    _ ≤ ∑ j ∈ J with a j = x, w j := by
        refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j hj _ => ?_)
        · obtain ⟨hjJ, hsub⟩ := mem_filter.1 hj
          exact mem_filter.2 ⟨hjJ, (mem_singleton.1 (hsub hx)).symm⟩
        · exact hw j (mem_filter.1 hj).1
    _ ≤ b := hb x

-- **Partial derivatives of a quadratic polynomial.** Let the terms be pairs `{a j, b j}` of
-- distinct coins with weights `w j ≥ 0`. Suppose that for every coin `x`, $\sum_{a_j = x} w_j
-- p_{b_j} + \sum_{b_j = x} w_j p_{a_j} \le B$, and for all coins `x, y`, $\sum_{a_j = x,\, b_j = y}
-- w_j + \sum_{a_j = y,\, b_j = x} w_j \le B$. Then every expected partial derivative with respect
-- to a nonempty set of coins is at most `B` (when `B ≥ 0`).
theorem ieffect_pair_le (p : α → I) (J : Finset ι) (a b : ι → α) (w : ι → ℝ)
    (hw : ∀ j ∈ J, 0 ≤ w j) (hab : ∀ j ∈ J, a j ≠ b j) {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ x, ∑ j ∈ J with a j = x, w j * (p (b j) : ℝ) +
      ∑ j ∈ J with b j = x, w j * (p (a j) : ℝ) ≤ B)
    (h2 : ∀ x y, ∑ j ∈ J with a j = x ∧ b j = y, w j + ∑ j ∈ J with a j = y ∧ b j = x, w j ≤ B)
    {A : Finset α} (hA : A.Nonempty) : ieffect p J (fun j => {a j, b j}) w A ≤ B := by
  classical
  unfold ieffect
  have hterm : ∀ j ∈ J, 0 ≤ w j * ∏ i ∈ ({a j, b j} : Finset α) \ A, (p i : ℝ) :=
    fun j hj => mul_nonneg (hw j hj) (prod_nonneg fun i _ => (p i).2.1)
  rcases Nat.lt_or_ge A.card 3 with h3 | h3
  · rcases Nat.lt_or_ge A.card 2 with h2' | h2'
    · -- `A = {x}`
      have h1c : A.card = 1 := by
        have := card_pos.2 hA
        omega
      obtain ⟨x, rfl⟩ := card_eq_one.1 h1c
      have hsplit : (J.filter fun j => ({x} : Finset α) ⊆ {a j, b j}) =
          (J.filter fun j => a j = x) ∪ (J.filter fun j => b j = x) := by
        ext j
        simp only [mem_filter, mem_union, singleton_subset_iff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hj, h | h⟩
          · exact Or.inl ⟨hj, h.symm⟩
          · exact Or.inr ⟨hj, h.symm⟩
        · rintro (⟨hj, h⟩ | ⟨hj, h⟩)
          · exact ⟨hj, Or.inl h.symm⟩
          · exact ⟨hj, Or.inr h.symm⟩
      rw [hsplit]
      refine (sum_union_le_of_nonneg ?_).trans ((add_le_add ?_ ?_).trans (h1 x))
      · intro j hj
        rcases mem_union.1 hj with hj | hj <;> exact hterm j (mem_filter.1 hj).1
      · refine le_of_eq (sum_congr rfl fun j hj => ?_)
        obtain ⟨hjJ, rfl⟩ := mem_filter.1 hj
        have : ({a j, b j} : Finset α) \ {a j} = {b j} := by
          ext i
          simp only [mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h | h, hne⟩
            · exact absurd h hne
            · exact h
          · rintro rfl
            exact ⟨Or.inr rfl, fun h => hab j hjJ h.symm⟩
        rw [this, prod_singleton]
      · refine le_of_eq (sum_congr rfl fun j hj => ?_)
        obtain ⟨hjJ, rfl⟩ := mem_filter.1 hj
        have : ({a j, b j} : Finset α) \ {b j} = {a j} := by
          ext i
          simp only [mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h | h, hne⟩
            · exact h
            · exact absurd h hne
          · rintro rfl
            exact ⟨Or.inl rfl, hab j hjJ⟩
        rw [this, prod_singleton]
    · -- `A = {x, y}`
      have h2c : A.card = 2 := by omega
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2c
      have heq : ∀ j ∈ J, ({x, y} : Finset α) ⊆ {a j, b j} → ({a j, b j} : Finset α) = {x, y} :=
        fun j hj hsub => (eq_of_subset_of_card_le hsub (by
          rw [card_pair hxy]
          exact card_le_two)).symm
      have hsplit : (J.filter fun j => ({x, y} : Finset α) ⊆ {a j, b j}) ⊆
          (J.filter fun j => a j = x ∧ b j = y) ∪ (J.filter fun j => a j = y ∧ b j = x) := by
        intro j hj
        obtain ⟨hjJ, hsub⟩ := mem_filter.1 hj
        have hx : x ∈ ({a j, b j} : Finset α) := hsub (mem_insert_self _ _)
        have hy : y ∈ ({a j, b j} : Finset α) := hsub (mem_insert_of_mem (mem_singleton_self _))
        simp only [mem_insert, mem_singleton] at hx hy
        simp only [mem_union, mem_filter]
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact absurd (hx.trans hy.symm) hxy
        · exact Or.inl ⟨hjJ, hx.symm, hy.symm⟩
        · exact Or.inr ⟨hjJ, hy.symm, hx.symm⟩
        · exact absurd (hx.trans hy.symm) hxy
      calc ∑ j ∈ J with ({x, y} : Finset α) ⊆ {a j, b j},
            w j * ∏ i ∈ ({a j, b j} : Finset α) \ {x, y}, (p i : ℝ)
          = ∑ j ∈ J with ({x, y} : Finset α) ⊆ {a j, b j}, w j := by
            refine sum_congr rfl fun j hj => ?_
            obtain ⟨hjJ, hsub⟩ := mem_filter.1 hj
            rw [heq j hjJ hsub, sdiff_self, bot_eq_empty, prod_empty, mul_one]
        _ ≤ ∑ j ∈ (J.filter fun j => a j = x ∧ b j = y) ∪
              (J.filter fun j => a j = y ∧ b j = x), w j :=
            sum_le_sum_of_subset_of_nonneg hsplit fun j hj _ => by
              rcases mem_union.1 hj with hj | hj <;> exact hw j (mem_filter.1 hj).1
        _ ≤ ∑ j ∈ J with a j = x ∧ b j = y, w j + ∑ j ∈ J with a j = y ∧ b j = x, w j :=
            sum_union_le_of_nonneg fun j hj => by
              rcases mem_union.1 hj with hj | hj <;> exact hw j (mem_filter.1 hj).1
        _ ≤ B := h2 x y
  · -- no term contains three coins
    have hempty : (J.filter fun j => A ⊆ {a j, b j}) = ∅ := by
      refine filter_eq_empty_iff.2 fun j _ hsub => ?_
      have := card_le_card hsub
      have := card_le_two (a := a j) (b := b j)
      omega
    rw [hempty, sum_empty]
    exact hB

/-- **The Kim–Vu threshold below a prescribed deviation.** If $B_0 \le a t$ and
$0 \le B_1 \le b$ with $t > 0$, $a \ge 0$, $b > 0$, and $\lambda$ satisfies
$256 \sqrt{ab}\,\lambda^2 \le \sqrt t$ and $256 b \lambda^2 \le t$, then
$128 \sqrt{\max(B_0, B_1) B_1}\,\lambda^2 \le t$. -/
private theorem kv_threshold_le {B₀ B₁ t a b lam : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < b)
    (hB₀ : B₀ ≤ a * t) (hB₁0 : 0 ≤ B₁) (hB₁ : B₁ ≤ b)
    (hl₁ : 256 * Real.sqrt (a * b) * lam ^ 2 ≤ Real.sqrt t) (hl₂ : 256 * b * lam ^ 2 ≤ t) :
    128 * Real.sqrt (max B₀ B₁ * B₁) * lam ^ 2 ≤ t := by
  have hmax : max B₀ B₁ * B₁ ≤ (a * t + b) * b := by
    have h1 : max B₀ B₁ ≤ a * t + b :=
      max_le (by nlinarith) (by nlinarith [mul_nonneg ha ht.le])
    exact mul_le_mul h1 hB₁ hB₁0 (by nlinarith [mul_nonneg ha ht.le])
  have hsq : Real.sqrt ((a * t + b) * b) ≤ Real.sqrt (a * b) * Real.sqrt t + b := by
    rw [Real.sqrt_le_left]
    · have h1 : (Real.sqrt (a * b) * Real.sqrt t) ^ 2 = a * b * t := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hb.le), Real.sq_sqrt ht.le]
      have h2 : 0 ≤ Real.sqrt (a * b) * Real.sqrt t :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    · positivity
  have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hl0 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hs0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  calc 128 * Real.sqrt (max B₀ B₁ * B₁) * lam ^ 2
      ≤ 128 * (Real.sqrt (a * b) * Real.sqrt t + b) * lam ^ 2 := by
        gcongr
        exact (Real.sqrt_le_sqrt hmax).trans hsq
    _ = (128 * Real.sqrt (a * b) * lam ^ 2) * Real.sqrt t + 128 * b * lam ^ 2 := by ring
    _ ≤ (Real.sqrt t / 2) * Real.sqrt t + t / 2 := by
        gcongr
        · linarith
        · linarith
    _ = t := by nlinarith

-- **Kim–Vu tail bound in the form used by the nibble.** Let `C` be the constant of `kimVu_two`. For
-- a polynomial `Y = ipoly J s w` in independent coins with positive weights and terms of at most
-- two coins, if $E[Y] = \mathrm{ieffect}(\emptyset) \le a t$, every expected partial derivative
-- with respect to a nonempty set of coins is at most `b`, and $\lambda > 1$ satisfies
-- $256 \sqrt{ab}\,\lambda^2 \le \sqrt t$ and $256 b \lambda^2 \le t$, then $P(|Y - E Y| > t) \le C
-- \exp(-\lambda + \log |\alpha|)$.
theorem kimVu_tail {C : ℝ}
    (hC : ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → I) (ι : Type)
      (J : Finset ι) (s : ι → Finset α) (w : ι → ℝ), (∀ j ∈ J, 0 < w j) →
      (∀ j ∈ J, (s j).card ≤ 2) → ∀ B₀ B₁ : ℝ, 0 ≤ B₁ → ieffect p J s w ∅ ≤ B₀ →
      (∀ A : Finset α, A.Nonempty → ieffect p J s w A ≤ B₁) → ∀ lam : ℝ, 1 < lam →
        (randomSubsetLaw p).real {ω | 128 * Real.sqrt (max B₀ B₁ * B₁) * lam ^ 2 <
            |ipoly J s w ω - ieffect p J s w ∅|} ≤
          C * Real.exp (-lam + Real.log (Fintype.card α)))
    {β : Type} [Fintype β] [DecidableEq β] (p : β → I) {κ : Type} (J : Finset κ)
    (s : κ → Finset β) (w : κ → ℝ) (hw : ∀ j ∈ J, 0 < w j) (hs : ∀ j ∈ J, (s j).card ≤ 2)
    {t a b lam : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 < b)
    (hB₀ : ieffect p J s w ∅ ≤ a * t)
    (hB₁ : ∀ A : Finset β, A.Nonempty → ieffect p J s w A ≤ b) (hlam : 1 < lam)
    (hl₁ : 256 * Real.sqrt (a * b) * lam ^ 2 ≤ Real.sqrt t) (hl₂ : 256 * b * lam ^ 2 ≤ t) :
    (randomSubsetLaw p).real {ω | t < |ipoly J s w ω - ieffect p J s w ∅|} ≤
      C * Real.exp (-lam + Real.log (Fintype.card β)) := by
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
    (hC β p κ J s w hw hs (a * t) b hb.le hB₀ hB₁ lam hlam)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact lt_of_le_of_lt (kv_threshold_le ht ha hb le_rfl hb.le le_rfl hl₁ hl₂) hω

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
