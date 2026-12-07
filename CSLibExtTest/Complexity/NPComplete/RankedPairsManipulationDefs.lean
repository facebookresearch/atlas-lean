/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RankedPairsManipulationDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.RankedPairsManipulation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (supporters)
open MetaMathlibExt.Complexity.NPComplete.SecondOrderCopelandManipulation
  (SecondOrderCopelandManipulationInstance WellFormed Candidate)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SecondOrderCopelandManipulationInstance) :
    rankedPairsManipulationDec (bitEncode i) = true ↔
      WellFormed i ∧ RankedPairsManipulationFeasible i := by
  simp [rankedPairsManipulationDec, bitDecode_bitEncode]

open MathlibExt.Order (StrictTotalOrder)

/-- Two candidates `0, 1`, the sincere votes `V`, and the candidate `p = 0`. -/
private abbrev two (V : List (List ℕ)) : SecondOrderCopelandManipulationInstance := ([0, 1], V, 0)

/-- The candidate `0` of `two V`. -/
private abbrev c₀ (V : List (List ℕ)) : Candidate (two V) := ⟨0, by simp⟩

/-- The candidate `1` of `two V`. -/
private abbrev c₁ (V : List (List ℕ)) : Candidate (two V) := ⟨1, by simp⟩

/-- Every candidate of `two V` is `0` or `1`. -/
private theorem cand_cases (V : List (List ℕ)) (a : Candidate (two V)) : a = c₀ V ∨ a = c₁ V := by
  obtain ⟨a, ha⟩ := a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The candidates ordered by their labels. -/
private def byLabel (C : List ℕ) : StrictTotalOrder {x : ℕ // x ∈ C} where
  lt a b := a.1 < b.1
  irrefl _ := lt_irrefl _
  trans h₁ h₂ := lt_trans h₁ h₂
  total h := lt_or_gt_of_ne fun e => h (Subtype.ext e)

private theorem byLabel_lt (C : List ℕ) (a b : {x : ℕ // x ∈ C}) :
    (byLabel C).lt a b ↔ a.1 < b.1 :=
  Iff.rfl

open Classical in
/-- A pair that ranked pairs fixes is one of the considered pairs. -/
private theorem mem_lockedPairs {Alt : Type} (σ : List (Alt × Alt)) (x : Alt × Alt)
    (h : x ∈ lockedPairs σ) : x ∈ σ := by
  have key : ∀ (σ init : List (Alt × Alt)), x ∈ σ.foldl
      (fun F e => if Relation.TransGen (fun x y => (x, y) ∈ F) e.2 e.1 then F else F ++ [e])
      init → x ∈ init ∨ x ∈ σ := by
    intro σ
    induction σ with
    | nil => exact fun _ h => Or.inl h
    | cons e σ ih =>
      intro init h
      rcases ih _ h with h | h
      · dsimp only at h
        split_ifs at h with he
        · exact Or.inl h
        · rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · exact Or.inr (by simp_all)
      · exact Or.inr (List.mem_cons_of_mem _ h)
  unfold lockedPairs at h
  simpa using key σ [] h

/-- With no fixed pair yet, the first considered pair is always fixed. -/
private theorem lockedPairs_single {Alt : Type} (e : Alt × Alt) : lockedPairs [e] = [e] := by
  unfold lockedPairs
  simp only [List.foldl_cons, List.foldl_nil]
  split_ifs with h
  · obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    simp at hc
  · rfl

/-- One vote `0 1` and a manipulator voting `0 1`: `0` beats `1` and ranked pairs puts `0`
on top. -/
private theorem sincere_win : RankedPairsManipulationFeasible (two [[0, 1]]) := by
  refine ⟨by simp, fun _ => byLabel _, fun k a b => ?_, [(c₀ _, c₁ _)], ⟨by simp, ?_, ?_, by simp⟩,
    fun q hq => ?_⟩
  · obtain ⟨k, hk⟩ := k
    change k < 1 at hk
    obtain rfl : k = 0 := by omega
    rcases cand_cases _ a with rfl | rfl <;> rcases cand_cases _ b with rfl | rfl <;>
      simp [byLabel_lt]
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    refine ⟨by decide, by simp, ?_⟩
    have : supporters (fun _ : Fin 2 => byLabel [0, 1]) (c₁ [[0, 1]]) (c₀ [[0, 1]]) =
        ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
      simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, byLabel_lt] at hv
      exact absurd hv (by decide)
    dsimp only
    erw [this]
    exact Nat.zero_le _
  · intro a b hab
    rcases cand_cases _ a with rfl | rfl <;> rcases cand_cases _ b with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact absurd rfl hab
  · rcases cand_cases _ q with rfl | rfl
    · exact absurd rfl hq
    · exact .single (by rw [lockedPairs_single]; simp)

/-- Two votes `1 0` give `1` a majority over `0` that one manipulator cannot overturn: the pair
`(0, 1)` is never considered, so nothing lifts `0` above `1`. -/
private theorem outvoted : ¬ RankedPairsManipulationFeasible (two [[1, 0], [1, 0]]) := by
  rintro ⟨hp, P, hP, σ, ⟨-, hσ, -, -⟩, htop⟩
  have h10 : ∀ k : Fin 2, (P k.castSucc).lt (c₁ _) (c₀ _) := fun k =>
    (hP k _ _).mpr (by fin_cases k <;> decide)
  have h01 : ∀ k : Fin 2, ¬ (P k.castSucc).lt (c₀ _) (c₁ _) := fun k h =>
    absurd ((hP k _ _).mp h) (by fin_cases k <;> decide)
  have big : 2 ≤ (supporters P (c₁ [[1, 0], [1, 0]]) (c₀ _)).card := by
    have : ({(0 : Fin 2).castSucc, (1 : Fin 2).castSucc} : Finset (Fin 3)) ⊆
        supporters P (c₁ _) (c₀ _) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | rfl
      · exact h10 0
      · exact h10 1
    exact (Finset.card_le_card this).trans' (by decide)
  have small : (supporters P (c₀ [[1, 0], [1, 0]]) (c₁ _)).card ≤ 1 := by
    have : supporters P (c₀ [[1, 0], [1, 0]]) (c₁ _) ⊆ {Fin.last 2} := by
      intro v hv
      simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_singleton]
      fin_cases v
      · exact absurd hv (h01 0)
      · exact absurd hv (h01 1)
      · rfl
    exact (Finset.card_le_card this).trans (by simp)
  have hnot : (c₀ [[1, 0], [1, 0]], c₁ _) ∉ σ := fun h => by
    have := (hσ _ h).2.2
    dsimp only at this
    omega
  have := htop (c₁ _) fun h => by simpa using congrArg Subtype.val h
  obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp this
  have hc' := mem_lockedPairs σ _ hc
  rcases cand_cases _ c with rfl | rfl
  · exact (hσ _ hc').1 (Subtype.ext rfl)
  · exact hnot hc'

/-- The decision problem accepts `two [[0, 1]]`. -/
example : rankedPairsManipulationDec (bitEncode (two [[0, 1]])) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, sincere_win⟩

/-- It rejects the well-formed instance with two votes `1 0`. -/
example : WellFormed (two [[1, 0], [1, 0]]) ∧
    rankedPairsManipulationDec (bitEncode (two [[1, 0], [1, 0]])) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [rankedPairsManipulationDec, bitDecode_bitEncode, outvoted]

/-- Malformed: an empty sincere vote; with one candidate the instance is still feasible. -/
example : RankedPairsManipulationFeasible ([0], [[]], 0) ∧
    ¬ WellFormed (([0], [[]], 0) : SecondOrderCopelandManipulationInstance) := by
  have one : ∀ a b : Candidate (([0], [[]], 0) : SecondOrderCopelandManipulationInstance),
      a = b := fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (by
        simp only [List.mem_singleton] at ha hb
        exact ha.trans hb.symm)
  refine ⟨⟨by simp, fun _ => byLabel _, fun k a b => ?_, [], ⟨by simp, by simp,
    fun a b hab => absurd (one a b) hab, by simp⟩, fun q hq => absurd (one q _) hq⟩,
    by unfold WellFormed; decide⟩
  rw [one a b]
  exact iff_of_false (fun h => lt_irrefl b.1 h) (lt_irrefl _)

/-- Malformed: `p` is not a candidate, which the feasibility condition also requires. -/
example : ¬ RankedPairsManipulationFeasible (([0, 1], [], 2) :
    SecondOrderCopelandManipulationInstance) := fun ⟨hp, _⟩ => by simp at hp

/-- A lone continuation bit is a truncated instance encoding. -/
example : rankedPairsManipulationDec [true] = false := by
  have h : bitDecode (α := SecondOrderCopelandManipulationInstance) [true] = none := rfl
  simp [rankedPairsManipulationDec, h]

end MetaMathlibExt.Complexity.NPComplete.RankedPairsManipulation
