/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Restricted signed fourfold sumsets with exactly one regular gap

For five strictly increasing positive integers, if exactly one consecutive gap equals twice
the least element, there are at least 26 distinct restricted signed sums of four elements.
The proof checks the paper's thirteen positive witnesses in each case and counts their negatives.

## References

* Mohan, Raj Kumar Mistri, and Ram Krishna Pandey, *Some Direct and Inverse Problems for the
  Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81,
  pp. 1–36, Lemma 5, pp. 24–27. https://math.colgate.edu/~integers/y81/y81.pdf
* The use of indexed coefficient vectors and the count by sign parallel
  `mem_four_of_indexed_coefficients` and `card_ge_of_positive_sums` in the companion proof
  `MathlibExt/Combinatorics/Additive/RestrictedSignedSumsetFourUnequalOuterGaps.lean`
  (https://github.com/facebookresearch/atlas-lean/pull/13832). Here each row is certified with
  both signs at once, and the two lists are concatenated before counting.
-/

open Finset

namespace MetaMathlibExt

-- A block is its first entry and a (possibly empty) list of remaining entries.
private def blockEntries (b : ℤ × List ℤ) : List ℤ := b.1 :: b.2

private def blockBelow (b c : ℤ × List ℤ) : Prop :=
  ∀ x ∈ blockEntries b, ∀ y ∈ blockEntries c, x < y

-- Adjacent blocks are strictly separated, including from the initial zero sentinel.
-- Within a block the order does not matter; its entries only need to be distinct.
private theorem count_signed_blocks {S : Finset ℤ} (blocks : List (ℤ × List ℤ))
    (hlen : (blocks.flatMap blockEntries).length = 13)
    (hc : ((0, []) :: blocks).IsChain blockBelow)
    (hi : ∀ b ∈ blocks, (blockEntries b).Nodup)
    (hm : ∀ x ∈ blocks.flatMap blockEntries, x ∈ S ∧ -x ∈ S) : (S.card : ℤ) ≥ 26 := by
  have : Trans blockBelow blockBelow blockBelow := ⟨by
    intro a b c hab hbc x hx y hy
    exact (hab x hx b.1 List.mem_cons_self).trans (hbc b.1 List.mem_cons_self y hy)⟩
  obtain ⟨hpos, hsep⟩ := List.pairwise_cons.mp hc.pairwise
  let xs := blocks.flatMap blockEntries
  have hd : xs.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    exact ⟨hi, hsep.imp fun h x hx y hy => ne_of_lt (h x hx y hy)⟩
  have hp (x : ℤ) (hx : x ∈ xs) : 0 < x := by
    obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx
    exact hpos b hb 0 List.mem_cons_self x hx
  have hboth : (xs ++ xs.map Neg.neg).Nodup := by
    refine List.nodup_append.mpr ⟨hd, hd.map neg_injective, ?_⟩
    intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have hxpos := hp x hx
    have hzpos := hp z hz
    omega
  have hsub : (xs ++ xs.map Neg.neg).toFinset ⊆ S := by
    intro x hx
    rcases List.mem_append.mp (List.mem_toFinset.mp hx) with h | h
    · exact (hm x h).1
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
      exact (hm z hz).2
  have hn := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hboth, List.length_append, List.length_map,
    show xs.length = 13 from hlen] at hn
  exact_mod_cast hn

set_option maxHeartbeats 1200000 in
-- Elaborating the signed rows and checking the adjacent blocks in all eight cases needs extra time.
/-- **Restricted signed fourfold sumsets when exactly one gap equals twice the least element.**
Let $a_1 < a_2 < a_3 < a_4 < a_5$ be integers with $a_1 > 0$, let $A = \{a_1, \ldots, a_5\}$ and
let $4^{\wedge}_{\pm} A$ be the restricted signed sumset of $A$. If exactly one of the four gaps
$a_{i+1} - a_i$ ($1 \le i \le 4$) equals $2a_1$, then $|4^{\wedge}_{\pm} A| \ge 26$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Lemma 5. -/
public theorem card_restrictedSignedSumset_four_ge_of_one_regular_gap
    (a : Fin 5 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hgaps : (Finset.univ.filter fun i : Fin 4 =>
      a i.succ - a i.castSucc = 2 * a 0).card = 1) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  let S := restrictedSignedSumset 4 (orderedFinset a)
  -- Extend coefficients from the five indices to the elements of the set.
  have signedRow (c : Fin 5 → ℤ) (hc : ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1)
      (hcard : ∑ i, |c i| = 4) :
      let z := ∑ i, c i * a i
      z ∈ S ∧ -z ∈ S := by
    dsimp only
    have signed (ε : ℤ) (hε : ε = -1 ∨ ε = 1) : ε * (∑ i, c i * a i) ∈ S := by
      classical
      let w := Function.extend a (fun i => ε * c i) 0
      have hw (i : Fin 5) : w (a i) = ε * c i := ha.injective.extend_apply _ _ i
      refine (mem_restrictedSignedSumset_iff _ _ _).mpr ⟨w, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [hw]
        rcases hε with rfl | rfl <;> rcases hc i with h | h | h <;> simp [h]
      · rw [orderedFinset, Finset.sum_image ha.injective.injOn]
        simp only [hw]
        rcases hε with rfl | rfl <;> simpa using hcard
      · rw [orderedFinset, Finset.sum_image ha.injective.injOn, Finset.mul_sum]
        simp only [hw, mul_assoc]
    exact ⟨by simpa using signed 1 (Or.inr rfl), by simpa using signed (-1) (Or.inl rfl)⟩
  have ha01 : a 0 < a 1 := ha (by decide)
  have ha12 : a 1 < a 2 := ha (by decide)
  have ha23 : a 2 < a 3 := ha (by decide)
  have ha34 : a 3 < a 4 := ha (by decide)
  -- Use the paper's names for the sums shared by the cases.
  let γ₁ := -a 0 + a 1 + a 2 - a 3
  let x₁ := -a 0 + a 1 - a 2 + a 3
  let x₂ := a 0 + a 1 - a 2 + a 3
  let x₃ := a 0 - a 1 + a 2 + a 3
  let x₄ := -a 0 + a 1 + a 2 + a 3
  let x₅ := a 0 + a 1 + a 2 + a 3
  let x₆ := a 0 + a 1 + a 2 + a 4
  let x₇ := a 0 + a 1 + a 3 + a 4
  let x₈ := a 0 + a 2 + a 3 + a 4
  let x₉ := a 1 + a 2 + a 3 + a 4
  let β₁ := -a 0 - a 1 + a 2 + a 3
  let β₂ := -a 0 - a 1 + a 2 + a 4
  let δ₁ := a 1 - a 2 - a 3 + a 4
  let δ₂ := -a 0 + a 1 - a 2 + a 4
  let z₁ := a 0 + a 1 + a 3 - a 4
  let z₃ := a 0 + a 1 - a 2 + a 4
  let z₄ := a 0 - a 1 + a 2 + a 4
  let z₅ := -a 0 + a 1 + a 2 + a 4
  let y₂ := -a 0 + a 1 - a 3 + a 4
  let y₄ := -a 0 - a 1 + a 3 + a 4
  let y₅ := a 0 - a 1 + a 3 + a 4
  let y₆ := -a 0 + a 1 + a 3 + a 4
  let y₇ := -a 0 + a 2 + a 3 + a 4
  have hγ₁ : γ₁ ∈ S ∧ -γ₁ ∈ S := by
    simpa [γ₁, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![-1, 1, 1, -1, 0] (by decide) (by decide)
  have hγabs : |γ₁| ∈ S ∧ -|γ₁| ∈ S := by
    rcases le_or_gt 0 γ₁ with h | h
    · simpa only [abs_of_nonneg h] using hγ₁
    · simpa only [abs_of_neg h, neg_neg] using hγ₁.symm
  have hx₁ : x₁ ∈ S ∧ -x₁ ∈ S := by
    simpa [x₁, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![-1, 1, -1, 1, 0] (by decide) (by decide)
  have hx₂ : x₂ ∈ S ∧ -x₂ ∈ S := by
    simpa [x₂, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![1, 1, -1, 1, 0] (by decide) (by decide)
  have hx₃ : x₃ ∈ S ∧ -x₃ ∈ S := by
    simpa [x₃, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![1, -1, 1, 1, 0] (by decide) (by decide)
  have hx₄ : x₄ ∈ S ∧ -x₄ ∈ S := by
    simpa [x₄, Fin.sum_univ_five] using signedRow ![-1, 1, 1, 1, 0] (by decide) (by decide)
  have hx₅ : x₅ ∈ S ∧ -x₅ ∈ S := by
    simpa [x₅, Fin.sum_univ_five] using signedRow ![1, 1, 1, 1, 0] (by decide) (by decide)
  have hx₆ : x₆ ∈ S ∧ -x₆ ∈ S := by
    simpa [x₆, Fin.sum_univ_five] using signedRow ![1, 1, 1, 0, 1] (by decide) (by decide)
  have hx₇ : x₇ ∈ S ∧ -x₇ ∈ S := by
    simpa [x₇, Fin.sum_univ_five] using signedRow ![1, 1, 0, 1, 1] (by decide) (by decide)
  have hx₈ : x₈ ∈ S ∧ -x₈ ∈ S := by
    simpa [x₈, Fin.sum_univ_five] using signedRow ![1, 0, 1, 1, 1] (by decide) (by decide)
  have hx₉ : x₉ ∈ S ∧ -x₉ ∈ S := by
    simpa [x₉, Fin.sum_univ_five] using signedRow ![0, 1, 1, 1, 1] (by decide) (by decide)
  have hβ₁ : β₁ ∈ S ∧ -β₁ ∈ S := by
    simpa [β₁, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![-1, -1, 1, 1, 0] (by decide) (by decide)
  have hβ₂ : β₂ ∈ S ∧ -β₂ ∈ S := by
    simpa [β₂, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![-1, -1, 1, 0, 1] (by decide) (by decide)
  have hδ₁ : δ₁ ∈ S ∧ -δ₁ ∈ S := by
    simpa [δ₁, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![0, 1, -1, -1, 1] (by decide) (by decide)
  have hδ₂ : δ₂ ∈ S ∧ -δ₂ ∈ S := by
    simpa [δ₂, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![-1, 1, -1, 0, 1] (by decide) (by decide)
  have hz₁ : z₁ ∈ S ∧ -z₁ ∈ S := by
    simpa [z₁, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![1, 1, 0, 1, -1] (by decide) (by decide)
  have hz₃ : z₃ ∈ S ∧ -z₃ ∈ S := by
    simpa [z₃, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![1, 1, -1, 0, 1] (by decide) (by decide)
  have hz₄ : z₄ ∈ S ∧ -z₄ ∈ S := by
    simpa [z₄, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![1, -1, 1, 0, 1] (by decide) (by decide)
  have hz₅ : z₅ ∈ S ∧ -z₅ ∈ S := by
    simpa [z₅, Fin.sum_univ_five] using signedRow ![-1, 1, 1, 0, 1] (by decide) (by decide)
  have hy₂ : y₂ ∈ S ∧ -y₂ ∈ S := by
    simpa [y₂, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![-1, 1, 0, -1, 1] (by decide) (by decide)
  have hy₄ : y₄ ∈ S ∧ -y₄ ∈ S := by
    simpa [y₄, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![-1, -1, 0, 1, 1] (by decide) (by decide)
  have hy₅ : y₅ ∈ S ∧ -y₅ ∈ S := by
    simpa [y₅, Fin.sum_univ_five, sub_eq_add_neg] using
      signedRow ![1, -1, 0, 1, 1] (by decide) (by decide)
  have hy₆ : y₆ ∈ S ∧ -y₆ ∈ S := by
    simpa [y₆, Fin.sum_univ_five] using signedRow ![-1, 1, 0, 1, 1] (by decide) (by decide)
  have hy₇ : y₇ ∈ S ∧ -y₇ ∈ S := by
    simpa [y₇, Fin.sum_univ_five] using signedRow ![-1, 0, 1, 1, 1] (by decide) (by decide)
  have hγlt : |γ₁| < x₁ := abs_lt.mpr ⟨by omega, by omega⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hgaps
  have gap (j : Fin 4) : a j.succ - a j.castSucc = 2 * a 0 ↔ j = i := by
    simpa only [mem_filter, mem_univ, true_and, mem_singleton] using
      Iff.of_eq (congrArg (j ∈ ·) hi)
  have h₀ := gap 0
  have h₁ := gap 1
  have h₂ := gap 2
  have h₃ := gap 3
  change a 1 - a 0 = 2 * a 0 ↔ (0 : Fin 4) = i at h₀
  change a 2 - a 1 = 2 * a 0 ↔ (1 : Fin 4) = i at h₁
  change a 3 - a 2 = 2 * a 0 ↔ (2 : Fin 4) = i at h₂
  change a 4 - a 3 = 2 * a 0 ↔ (3 : Fin 4) = i at h₃
  clear hi gap hgaps
  fin_cases i <;> norm_num at h₀ h₁ h₂ h₃
  case' «0» => -- Case A: repair a collision of y₇ and x₆ with y₅.
    have hγpos : 0 < |γ₁| := abs_pos.mpr (by omega)
    by_cases h : y₇ = x₆
    case' pos =>
      refine count_signed_blocks (S := S)
        [(|γ₁|, []), (x₁, []), (x₂, [δ₂]), (z₃, []), (z₄, []), (y₅, []), (z₅, []), (x₆, [y₆]),
          (x₇, []), (x₈, []), (x₉, [])] rfl ?_ ?_ (by
          simp only [List.flatMap_cons, List.flatMap_nil, blockEntries, List.cons_append,
            List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
            implies_true, and_true]
          exact ⟨hγabs, hx₁, hx₂, hδ₂, hz₃, hz₄, hy₅, hz₅, hx₆, hy₆, hx₇, hx₈, hx₉⟩)
    case' neg =>
      refine count_signed_blocks (S := S)
        [(|γ₁|, []), (x₁, []), (x₂, [δ₂]), (z₃, []), (z₄, []), (z₅, []), (x₆, [y₆, x₇, y₇]),
          (x₈, []), (x₉, [])] rfl ?_ ?_ (by
          simp only [List.flatMap_cons, List.flatMap_nil, blockEntries, List.cons_append,
            List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
            implies_true, and_true]
          exact ⟨hγabs, hx₁, hx₂, hδ₂, hz₃, hz₄, hz₅, hx₆, hy₆, hx₇, hy₇, hx₈, hx₉⟩)
  case' «1» => -- Case B: try δ₂, then δ₁, then y₂.
    by_cases h : δ₂ = β₁
    case' pos =>
      by_cases h' : δ₁ = x₁
      case' pos =>
        refine count_signed_blocks (S := S)
          [(x₁, []), (x₂, []), (y₂, []), (δ₂, []), (z₃, []), (β₂, []), (y₄, [z₄]), (y₅, []),
            (y₆, []), (x₇, []), (x₈, []), (x₉, [])] rfl ?_ ?_ (by
            simp only [List.flatMap_cons, List.flatMap_nil, blockEntries, List.cons_append,
              List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
              implies_true, and_true]
            exact ⟨hx₁, hx₂, hy₂, hδ₂, hz₃, hβ₂, hy₄, hz₄, hy₅, hy₆, hx₇, hx₈, hx₉⟩)
      case' neg =>
        refine count_signed_blocks (S := S)
          [(x₁, [δ₁]), (x₂, []), (δ₂, []), (z₃, []), (β₂, []), (y₄, [z₄]), (y₅, []), (y₆, []),
            (x₇, []), (x₈, []), (x₉, [])] rfl ?_ ?_ (by
            simp only [List.flatMap_cons, List.flatMap_nil, blockEntries, List.cons_append,
              List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
              implies_true, and_true]
            exact ⟨hx₁, hδ₁, hx₂, hδ₂, hz₃, hβ₂, hy₄, hz₄, hy₅, hy₆, hx₇, hx₈, hx₉⟩)
    case' neg =>
      refine count_signed_blocks (S := S)
        [(x₁, []), (x₂, [β₁, δ₂, z₃]), (β₂, []), (y₄, [z₄]), (y₅, []), (y₆, []), (x₇, []),
          (x₈, []), (x₉, [])] rfl ?_ ?_ (by
          simp only [List.flatMap_cons, List.flatMap_nil, blockEntries, List.cons_append,
            List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
            implies_true, and_true]
          exact ⟨hx₁, hx₂, hβ₁, hδ₂, hz₃, hβ₂, hy₄, hz₄, hy₅, hy₆, hx₇, hx₈, hx₉⟩)
  case' «2» => -- Case C: if x₂ = β₁, use the increasing list on p. 27.
    have hγpos : 0 < |γ₁| := abs_pos.mpr (by omega)
    by_cases h : x₂ = β₁
    case' pos =>
      let u₁ := -a 0 + a 2 - a 3 + a 4
      let u₂ := a 0 + a 2 - a 3 + a 4
      let u₃ := -a 0 - a 2 + a 3 + a 4
      let u₄ := a 0 - a 2 + a 3 + a 4
      have hu₁ : u₁ ∈ S ∧ -u₁ ∈ S := by
        simpa [u₁, Fin.sum_univ_five, sub_eq_add_neg] using
          signedRow ![-1, 0, 1, -1, 1] (by decide) (by decide)
      have hu₂ : u₂ ∈ S ∧ -u₂ ∈ S := by
        simpa [u₂, Fin.sum_univ_five, sub_eq_add_neg] using
          signedRow ![1, 0, 1, -1, 1] (by decide) (by decide)
      have hu₃ : u₃ ∈ S ∧ -u₃ ∈ S := by
        simpa [u₃, Fin.sum_univ_five, sub_eq_add_neg] using
          signedRow ![-1, 0, -1, 1, 1] (by decide) (by decide)
      have hu₄ : u₄ ∈ S ∧ -u₄ ∈ S := by
        simpa [u₄, Fin.sum_univ_five, sub_eq_add_neg] using
          signedRow ![1, 0, -1, 1, 1] (by decide) (by decide)
      refine count_signed_blocks (S := S)
        [(y₂, []), (u₁, []), (δ₂, []), (u₂, []), (β₂, []), (u₃, []), (z₄, []), (u₄, []), (y₅, []),
          (y₆, []), (x₇, []), (x₈, []), (x₉, [])] rfl ?_ ?_ (by
          simp only [List.flatMap_cons, List.flatMap_nil, blockEntries, List.cons_append,
            List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
            implies_true, and_true]
          exact ⟨hy₂, hu₁, hδ₂, hu₂, hβ₂, hu₃, hz₄, hu₄, hy₅, hy₆, hx₇, hx₈, hx₉⟩)
    case' neg =>
      refine count_signed_blocks (S := S)
        [(|γ₁|, []), (x₁, []), (x₂, [β₁]), (x₃, []), (x₄, []), (x₅, [z₅]), (x₆, []), (x₇, [y₇]),
          (x₈, []), (x₉, [])] rfl ?_ ?_ (by
          simp only [List.flatMap_cons, List.flatMap_nil, blockEntries, List.cons_append,
            List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
            implies_true, and_true]
          exact ⟨hγabs, hx₁, hx₂, hβ₁, hx₃, hx₄, hx₅, hz₅, hx₆, hx₇, hy₇, hx₈, hx₉⟩)
  case' «3» => -- Case D: there is no further collision case.
    refine count_signed_blocks (S := S)
      [(z₁, []), (x₁, [y₂]), (δ₂, []), (β₂, []), (y₄, [z₄]), (y₅, []), (y₆, []), (x₇, [y₇]),
        (x₈, []), (x₉, [])] rfl ?_ ?_ (by
        simp only [List.flatMap_cons, List.flatMap_nil, blockEntries, List.cons_append,
          List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true]
        exact ⟨hz₁, hx₁, hy₂, hδ₂, hβ₂, hy₄, hz₄, hy₅, hy₆, hx₇, hy₇, hx₈, hx₉⟩)
  -- Only compare adjacent blocks and check for collisions within each block.
  all_goals
    clear signedRow hγ₁ hγabs hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hx₇ hx₈ hx₉ hβ₁ hβ₂ hδ₁ hδ₂
      hz₁ hz₃ hz₄ hz₅ hy₂ hy₄ hy₅ hy₆ hy₇
    try clear hu₁ hu₂ hu₃ hu₄
    as_aux_lemma =>
      first
      | rw [List.isChain_cons_cons]
        simp only [List.isChain_cons_cons, List.IsChain.singleton, blockBelow, blockEntries,
          List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      | simp only [List.forall_mem_cons, blockEntries, List.nodup_cons, List.nodup_nil]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, false_implies,
          implies_true, and_true, true_and, not_or]
      repeat' apply And.intro
      all_goals omega

end MetaMathlibExt
