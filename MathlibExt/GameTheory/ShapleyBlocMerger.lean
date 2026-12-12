/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValueFormula
public import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-! # Merging members of a veto coalition -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ShapleyBlocMerger

open Finset MathlibExt.GameTheory.ShapleyValue

private theorem veto {I : Type*} [Fintype I] [DecidableEq I] (T : Finset I) (i : I) :
    shapleyFormula (unanimity T) i = if i ∈ T then 1 / (T.card : ℝ) else 0 := by
  by_cases empty : T=∅
  · subst T; simp [unanimity_zero]
  · exact forced_unanimity shapleyFormula shapleyFormula_isEfficient shapleyFormula_isSymmetric
      shapleyFormula_satisfiesNullPlayerAxiom T empty i

/-- **Payments for a veto requirement before and after a bloc forms.** Let $S$ be a finite
subset of the bloc and $T$ a finite subset of outsiders in a finite population. A unit of
worth is available only when all players in both sets participate. Replacing the bloc by
one representative makes that representative necessary exactly when $S$ was nonempty. Before
merging the bloc's total Shapley payment is $|S|/(|S|+|T|)$; afterwards it is zero for empty
$S$ and $1/(1+|T|)$ otherwise. An empty veto set denotes the zero game here.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 12.3.2, p. 207, and the proof of Theorem
12.3.5, p. 209, split a veto dividend equally among its required players. The comparison after
identifying all bloc players with one representative is proved here. -/
theorem veto_merger {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : Finset I) (T : Finset J) :
    let C := S.disjSum T; let D := (if S=∅ then (∅ : Finset Unit) else {()}).disjSum T
    ((∑ i : I, shapleyFormula (unanimity C) (Sum.inl i)) = S.card / ((S.card : ℝ) + T.card)) ∧
    shapleyFormula (unanimity D) (Sum.inl ()) = (if S=∅ then 0 else 1 / (1 + (T.card : ℝ))) := by
  intro C D; constructor
  · simp_rw [veto]; dsimp [C]; simp only [inl_mem_disjSum, card_disjSum, Nat.cast_add]
    rw [← sum_filter]; simp; ring
  · rw [veto]; dsimp [D]; by_cases h : S=∅ <;> simp [h, card_disjSum]

/-- **Shapley payments for a whole portfolio of veto dividends.** On finite populations,
combine a finite collection of veto requirements with real coefficients, allowing overlaps,
negative coefficients and repeated outsider sets. Merging the bloc replaces its nonempty
requirements by one common representative. The original bloc total and the new representative's
payment are the respective coefficient-weighted sums of the before and after unit shares.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, proof of Theorem 12.3.5, p. 209, adds veto shares
linearly. The resulting portfolio identity for two different player populations is proved here. -/
theorem portfolio {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    [DecidableEq J] (s : K → Finset I) (t : K → Finset J) (d : K → ℝ) :
    let C := fun k => (s k).disjSum (t k)
    let D := fun k => (if s k=∅ then (∅ : Finset Unit) else {()}).disjSum (t k)
    ((∑ i : I, shapleyFormula (∑ k, d k • unanimity (C k)) (Sum.inl i)) =
      ∑ k, d k * ((s k).card / (((s k).card : ℝ) + (t k).card))) ∧
    shapleyFormula (∑ k, d k • unanimity (D k)) (Sum.inl ()) =
      ∑ k, d k * (if s k=∅ then 0 else 1 / (1 + ((t k).card : ℝ))) := by
  intro C D; simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · rw [sum_comm]; apply sum_congr rfl; intro k _; rw [← mul_sum, (veto_merger (s k) (t k)).1]
  · apply sum_congr rfl; intro k _; rw [(veto_merger (s k) (t k)).2]

private def separate (r q : ℕ) : ℝ := r / ((r : ℝ) + q)
private def joined (r q : ℕ) : ℝ := if r=0 then 0 else 1 / (1 + (q : ℝ))

private theorem unit_loss (r q : ℕ) :
    0 ≤ separate r q - joined r q ∧ (0 < separate r q - joined r q ↔ 1 < r ∧ 0 < q) := by
  cases r with
  | zero => simp [separate, joined]
  | succ r =>
    have den : 0 < ((r : ℝ) + 1 + q) * (1 + q) := by positivity
    have eq : (separate (r + 1) q - joined (r + 1) q) * (((r : ℝ) + 1 + q) * (1 + q)) =
        (r : ℝ) * q := by
      simp [separate, joined]; field_simp; ring
    have nn : 0 ≤ separate (r + 1) q - joined (r + 1) q := by
      by_contra! neg; nlinarith only [eq, mul_neg_of_neg_of_pos neg den,
        mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    refine ⟨nn, ?_⟩; constructor
    · intro pos; have k : (0 : ℝ) < (r : ℝ) * q := eq ▸ mul_pos pos den
      by_cases a : r=0 <;> by_cases b : q=0 <;> simp_all; omega
    · rintro ⟨a, b⟩; apply lt_of_le_of_ne nn; intro zero; rw [← zero, zero_mul] at eq
      have rpos : 0 < r := by omega
      exact (mul_pos (Nat.cast_pos.mpr rpos : 0 < (r : ℝ)) (Nat.cast_pos.mpr b)).ne' eq.symm

/-- **A bloc loses payment precisely on positive mixed dividends.** For a finite sum of veto
games with nonnegative coefficients, let $r_k$ count the required bloc members for term $k$
and $q_k$ the required outsiders. Add the bloc payments computed by the single-dividend
formula, using linearity of the Shapley value. Merging never increases their sum. It strictly
decreases it exactly when a positive dividend needs at least two members and one outsider.
All group sizes, including zero, are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, proof of Theorem 12.3.5, p. 209, uses linearity
on veto dividends. The merger loss and its strictness criterion for nonnegative dividends
are proved here. -/
theorem dividend_loss {K : Type*} [Fintype K] (d : K → ℝ) (r q : K → ℕ) (hd : ∀ k, 0 ≤ d k) :
    let old := ∑ k, d k * ((r k : ℝ) / ((r k : ℝ) + q k))
    let newPay := ∑ k, d k * (if r k=0 then 0 else 1 / (1 + (q k : ℝ)))
    newPay ≤ old ∧ (newPay < old ↔ ∃ k, 0 < d k ∧ 1 < r k ∧ 0 < q k) := by
  intro old newPay
  let L := fun k => separate (r k) (q k) - joined (r k) (q k)
  have eq : old - newPay = ∑ k, d k * L k := by
    dsimp [old, newPay, L, separate, joined]; simp_rw [mul_sub, sum_sub_distrib]
  have nn (k) : 0 ≤ d k * L k := mul_nonneg (hd k) (unit_loss ..).1
  refine ⟨by linarith [sum_nonneg (s := univ) (fun k _ => nn k)], ?_⟩
  constructor
  · intro strict; by_contra! no
    have z : (∑ k, d k * L k)=0 := by
      apply sum_eq_zero; intro k _; rcases (hd k).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · have le : ¬ 0 < L k := fun pos => (not_lt_of_ge (no k h ((unit_loss ..).2.1 pos).1))
            ((unit_loss ..).2.1 pos).2
        rw [le_antisymm (le_of_not_gt le) (unit_loss ..).1, mul_zero]
    linarith
  · rintro ⟨k, h, a, b⟩; have pos := mul_pos h ((unit_loss (r k) (q k)).2.2 ⟨a, b⟩)
    have le := single_le_sum (s := univ) (fun k _ => nn k) (mem_univ k)
    change 0 < d k * L k at pos; linarith

end MathlibExt.GameTheory.ShapleyBlocMerger
