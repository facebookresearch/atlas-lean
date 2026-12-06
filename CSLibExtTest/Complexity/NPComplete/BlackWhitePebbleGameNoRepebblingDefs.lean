/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BlackWhitePebbleGameNoRepebblingDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.BlackWhitePebbleGameNoRepebbling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : BlackWhitePebbleGameNoRepebblingInstance) :
    blackWhitePebbleGameNoRepebblingDec (bitEncode i) = true ↔ WellFormed i ∧ BlackWhitePebbleGameNoRepebblingFeasible i := by
  simp [blackWhitePebbleGameNoRepebblingDec, bitDecode_bitEncode]

/-- One vertex, the root, with one pebble. -/
private abbrev one : BlackWhitePebbleGameNoRepebblingInstance := (1, [], 0, 1)

/-- The arc `0 → 1` with root `1` and one pebble. -/
private abbrev pair : BlackWhitePebbleGameNoRepebblingInstance := (2, [(0, 1)], 1, 1)

/-- Place a black pebble on a vertex with no predecessor, then remove it. -/
private def once {n : ℕ} (v : Fin n) (t : ℕ) : Finset (Fin n) × Finset (Fin n) :=
  if t = 1 then ({v}, ∅) else (∅, ∅)

/-- A root with no predecessor is pebbled once with one pebble. -/
private theorem feasible_once (i : BlackWhitePebbleGameNoRepebblingInstance) (v : Fin i.1)
    (hv : (v : ℕ) = i.2.2.1) (hpred : ∀ u, ¬ (Graph i).Adj u v) (hk : 1 ≤ i.2.2.2) :
    BlackWhitePebbleGameNoRepebblingFeasible i := by
  refine ⟨2, once v, by simp [once], by simp [once], fun t ht => ?_, fun t ht => ?_,
    ⟨1, by omega, v, by simp [once], hv⟩, fun w t ht t' ht' h1 h2 h3 h4 => ?_⟩
  · interval_cases t
    · exact Or.inl ⟨v, by simp [once], fun u h => absurd h (hpred u), by simp [once]⟩
    · exact Or.inr (Or.inl ⟨v, by simp [once], by simp [once]⟩)
  · unfold once
    split_ifs
    · simpa using hk
    · simp
  · interval_cases t <;> interval_cases t' <;> simp_all [once]

/-- The arcs of `pair` go only from `0` to `1`, so no vertex reaches itself. -/
private theorem pair_acyclic (v : Fin pair.1) : ¬ Relation.TransGen (Graph pair).Adj v v := by
  have key : ∀ a b, Relation.TransGen (Graph pair).Adj a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b hab
    induction hab with
    | single h => simpa [Graph] using h
    | tail _ h ih =>
      have := (show _ ∧ _ by simpa [Graph] using h).1
      omega
  intro h
  have := key v v h
  omega

/-- With one pebble the root `1` of `pair` is never pebbled. A black pebble on `1` needs a pebble
on its predecessor `0`. A white pebble on `1` must be removed before the end, which needs a pebble
on `0` too. Either way two pebbles are down at once. -/
private theorem pair_not_feasible : ¬ BlackWhitePebbleGameNoRepebblingFeasible pair := by
  rintro ⟨T, c, h0, hT, hmove, hcard, ⟨t0, ht0, v, hv, hvr⟩, -⟩
  have hv1 : v = ⟨1, by decide⟩ := Fin.ext hvr
  subst hv1
  have adj01 : (Graph pair).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by simp [Graph]
  have ne01 : (⟨0, by decide⟩ : Fin pair.1) ≠ ⟨1, by decide⟩ := by decide
  have card2 : ∀ B W : Finset (Fin pair.1), ⟨0, by decide⟩ ∈ B ∪ W → ⟨1, by decide⟩ ∈ W →
      2 ≤ B.card + W.card := by
    intro B W h0 h1
    rcases Finset.mem_union.1 h0 with hb | hw
    · have := Finset.card_pos.2 ⟨_, hb⟩
      have := Finset.card_pos.2 ⟨_, h1⟩
      omega
    · have hsub : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin pair.1)) ⊆ W := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_pair ne01] at this
      omega
  have hA : ∀ t ≤ T, (⟨1, by decide⟩ : Fin pair.1) ∉ (c t).1 := by
    intro t ht
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      have ih := ih (by omega)
      have hct := hcard (t + 1) ht
      rcases hmove t (by omega) with ⟨w, hw, hpre, hc⟩ | ⟨w, hw, hc⟩ | ⟨w, hw, hc⟩ |
          ⟨w, hw, hpre, hc⟩
      · rw [hc] at hct ⊢
        dsimp only at hct
        change _ + _ ≤ 1 at hct
        intro h1
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · rw [Finset.card_insert_of_notMem fun h => hw (Finset.mem_union_left _ h)] at hct
          rcases Finset.mem_union.1 (hpre _ adj01) with hb | hw'
          · have := Finset.card_pos.2 ⟨_, hb⟩
            omega
          · have := Finset.card_pos.2 ⟨_, hw'⟩
            omega
        · exact ih h1
      · rw [hc]
        exact fun h => ih (Finset.mem_of_mem_erase h)
      · rw [hc]
        exact ih
      · rw [hc]
        exact ih
  have hW0 : (⟨1, by decide⟩ : Fin pair.1) ∈ (c t0).2 :=
    (Finset.mem_union.1 hv).resolve_left (hA t0 ht0)
  have hB : ∃ t', t' < T ∧ (⟨1, by decide⟩ : Fin pair.1) ∈ (c t').2 ∧
      (⟨1, by decide⟩ : Fin pair.1) ∉ (c (t' + 1)).2 := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    have hall : ∀ s, t0 + s ≤ T → (⟨1, by decide⟩ : Fin pair.1) ∈ (c (t0 + s)).2 := by
      intro s
      induction s with
      | zero => intro _; simpa using hW0
      | succ s ih => intro hs; exact hne (t0 + s) (by omega) (ih (by omega))
    have := hall (T - t0) (by omega)
    rw [show t0 + (T - t0) = T by omega, hT] at this
    simp at this
  obtain ⟨t', ht', hin, hout⟩ := hB
  have hc1 : (c t').1.card + (c t').2.card ≤ 1 := hcard t' ht'.le
  rcases hmove t' ht' with ⟨w, hw, hpre, hc⟩ | ⟨w, hw, hc⟩ | ⟨w, hw, hc⟩ | ⟨w, hw, hpre, hc⟩
  · rw [hc] at hout
    exact hout hin
  · rw [hc] at hout
    exact hout hin
  · rw [hc] at hout
    exact hout (Finset.mem_insert_of_mem hin)
  · rw [hc] at hout
    have hw1 : w = ⟨1, by decide⟩ := by
      by_contra hne
      exact hout (Finset.mem_erase.2 ⟨Ne.symm hne, hin⟩)
    subst hw1
    have := card2 _ _ (hpre _ adj01) hin
    omega

/-- The decision problem accepts one vertex, the root, with one pebble. -/
example : blackWhitePebbleGameNoRepebblingDec (bitEncode one) = true :=
  (dec_bitEncode _).2 ⟨⟨by decide, by decide, fun v h => by
    cases h with
    | single h => simp [Graph] at h
    | tail _ h => simp [Graph] at h, by decide, by decide, by decide, by decide⟩,
    feasible_once one ⟨0, by decide⟩ rfl (fun u h => by simp [Graph] at h) le_rfl⟩

/-- It rejects the arc `0 → 1` with root `1` and one pebble, a well-formed instance. -/
example : WellFormed pair ∧ blackWhitePebbleGameNoRepebblingDec (bitEncode pair) = false :=
  ⟨⟨by decide, by decide, pair_acyclic, by decide, by decide, by decide, by decide⟩, by
    simp [blackWhitePebbleGameNoRepebblingDec, bitDecode_bitEncode, pair_not_feasible]⟩

/-- It rejects a malformed feasible instance: with the arc `1 → 0` the root `1` has an outgoing
arc and no predecessor, so one pebble on it suffices, and only well formedness rejects it. -/
example : BlackWhitePebbleGameNoRepebblingFeasible
      ((2, [(1, 0)], 1, 1) : BlackWhitePebbleGameNoRepebblingInstance) ∧
    blackWhitePebbleGameNoRepebblingDec
      (bitEncode ((2, [(1, 0)], 1, 1) : BlackWhitePebbleGameNoRepebblingInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(1, 0)], 1, 1) : BlackWhitePebbleGameNoRepebblingInstance) :=
    fun h => absurd (h.2.2.2.2.1 (1, 0) (by simp)) (by decide)
  exact ⟨feasible_once _ ⟨1, by decide⟩ rfl (fun u h => by simp [Graph] at h) le_rfl, by
    simp [blackWhitePebbleGameNoRepebblingDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : blackWhitePebbleGameNoRepebblingDec [true] = false := by
  have h : bitDecode (α := BlackWhitePebbleGameNoRepebblingInstance) [true] = none := rfl
  simp [blackWhitePebbleGameNoRepebblingDec, h]

end MetaMathlibExt.Complexity.NPComplete.BlackWhitePebbleGameNoRepebbling
