/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.PRFVerificationMAC
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! # The random-function bound and the direct PRF hybrid

Before the first winning verification, replaying signed pairs and rejecting
all other guesses gives the same answers as the real verifier. In that
replay-only run the selected guess depends only on the signing answers.
This avoids a false claim about conditioning on previous failed guesses.

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6,
Theorem 6.1 and Exercise 6.2.
-/

@[expose] public section

namespace Cslib.Crypto.PRF.VerificationMAC

open Cslib.Crypto.Framework Finset
open scoped BigOperators

variable {M T K S : Type*} [DecidableEq M] [DecidableEq T]

private def selectedGuess (fallback : M × T) (j : ℕ) (signed : List (M × T)) :
    Forger M T → OracleComp M T (M × T)
  | .pure _ => .pure fallback
  | .liftBind (.inl m) k => .liftBind m fun y => selectedGuess fallback j ((m, y) :: signed) (k y)
  | .liftBind (.inr p) k => match j with
    | 0 => .pure p
    | j + 1 => selectedGuess fallback j signed (k ⟨decide (p ∈ signed)⟩)

private def Consistent (O : M → T) (signed : List (M × T)) : Prop :=
  ∀ p ∈ signed, O p.1 = p.2

omit [DecidableEq M] [DecidableEq T] in
private theorem Consistent.cons {O : M → T} {signed : List (M × T)}
    (h : Consistent O signed) (m : M) : Consistent O ((m, O m) :: signed) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · rfl
  · exact h _ hp

omit [DecidableEq M] [DecidableEq T] in
private theorem fresh_msg_of_valid {O : M → T} {signed : List (M × T)} {p : M × T}
    (h : Consistent O signed) (ha : O p.1 = p.2) (hf : p ∉ signed) :
    p.1 ∉ signed.map Prod.fst := by
  intro hm
  obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
  have hqtag := h q hq
  rw [he, ha] at hqtag
  have hqp : q = p := Prod.ext he hqtag.symm
  exact hf (hqp ▸ hq)

private theorem exists_selected_win (O : M → T) (fallback : M × T)
    (signed : List (M × T)) (c : Forger M T) (qs qv : ℕ)
    (hBudget : QueryBounded qs qv c) (hLog : Consistent O signed)
    (hWin : run O signed c = true) :
    ∃ j < qv, MacWins O (selectedGuess fallback j signed c) ∧
      ((selectedGuess fallback j signed c).run O).1 ∉ signed.map Prod.fst := by
  induction c generalizing signed qs qv with
  | pure _ => simp [run] at hWin
  | liftBind a k ih =>
    cases a with
    | inl m =>
      obtain ⟨j, hj, hw, hf⟩ := ih (O m) _ _ _ (hBudget.2 _) (hLog.cons m) hWin
      change ((selectedGuess fallback j ((m, O m) :: signed) (k (O m))).run O).1 ∉
        m :: signed.map Prod.fst at hf
      rw [List.mem_cons, not_or] at hf
      refine ⟨j, hj, ⟨hw.1, ?_⟩, hf.2⟩
      intro hm
      exact (List.mem_cons.mp hm).elim hf.1 hw.2
    | inr p =>
      by_cases h : O p.1 = p.2 ∧ p ∉ signed
      · refine ⟨0, hBudget.1, ?_, fresh_msg_of_valid hLog h.1 h.2⟩
        exact ⟨h.1, List.not_mem_nil⟩
      · have hr : decide (p ∈ signed) = decide (O p.1 = p.2) := by
          apply decide_eq_decide.mpr
          exact ⟨hLog p, fun ha => by
            by_contra hf
            exact h ⟨ha, hf⟩⟩
        have hTail : run O signed (k ⟨decide (O p.1 = p.2)⟩) = true := by
          simpa only [run, ite_eq_right h] using hWin
        obtain ⟨j, hj, hw, hf⟩ := ih _ _ _ _ (hBudget.2 _) hLog hTail
        refine ⟨j + 1, by omega, ?_, ?_⟩
        · simpa only [selectedGuess, hr] using hw
        · simpa only [selectedGuess, hr] using hf

variable [Fintype M] [Fintype T]

private theorem card_run_wins_mul_le (fallback : M × T) (c : Forger M T) (qs qv : ℕ)
    (h : QueryBounded qs qv c) :
    (univ.filter fun O : M → T => run O [] c = true).card * Fintype.card T ≤
      qv * Fintype.card (M → T) := by
  classical
  let W (j : Fin qv) := univ.filter fun O : M → T => MacWins O (selectedGuess fallback j [] c)
  have hsub : (univ.filter fun O : M → T => run O [] c = true) ⊆ univ.biUnion W := by
    intro O hO
    obtain ⟨j, hj, hw, _⟩ := exists_selected_win O fallback [] c qs qv h
      (by simp [Consistent]) (mem_filter.1 hO).2
    exact mem_biUnion.2 ⟨⟨j, hj⟩, mem_univ _, mem_filter.2 ⟨mem_univ _, hw⟩⟩
  calc _ ≤ (∑ j : Fin qv, (W j).card) * Fintype.card T :=
      Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _j : Fin qv, Fintype.card (M → T) := by
      rw [sum_mul]
      exact sum_le_sum fun j _ => card_macWins_mul_le (selectedGuess fallback j [] c)
    _ = _ := by simp

variable [Nonempty M] [Nonempty T] [Fintype S] [Nonempty S]

/-- In the random world, winning has probability at most `qv / |T|`.
The proof covers adaptive repeated guesses at the same message: it takes
a union over first-success positions, not a conditional probability of
`1 / |T|` after failures at that same message.

Derived here by replaying only known signed pairs and applying the pinned
single fresh-target counting lemma at each selected position.

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6,
Theorem 6.1 and Exercise 6.2. -/
theorem prfRand_reduction_le (A : S → Forger M T) (qs qv : ℕ)
    (h : ∀ s, QueryBounded qs qv (A s)) :
    winProb (prfRand (fun s => reduction [] (A s))) ≤ (qv : ℝ) / Fintype.card T := by
  classical
  let fallback : M × T := Classical.choice inferInstance
  have hsplit : (univ.filter fun ω : (M → T) × S => run ω.1 [] (A ω.2) = true).card =
      ∑ s : S, (univ.filter fun O : M → T => run O [] (A s) = true).card := by
    calc _ = ∑ ω : (M → T) × S, if run ω.1 [] (A ω.2) = true then (1 : ℕ) else 0 :=
        (sum_boole (R := ℕ) _ _).symm
      _ = _ := by
        rw [Fintype.sum_prod_type, sum_comm]
        exact sum_congr rfl fun _ _ => sum_boole (R := ℕ) _ _
  have hc : (univ.filter fun ω : (M → T) × S => run ω.1 [] (A ω.2) = true).card *
      Fintype.card T ≤ qv * Fintype.card ((M → T) × S) := by
    rw [hsplit, sum_mul]
    calc _ ≤ ∑ _s : S, qv * Fintype.card (M → T) :=
        sum_le_sum fun s _ => card_run_wins_mul_le fallback (A s) qs qv (h s)
      _ = _ := by simp [Nat.mul_left_comm, Nat.mul_comm]
  rw [prfRand, winProb_map_uniform, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast Fintype.card_pos)]
  simp only [run_reduction]
  exact_mod_cast hc

variable [Fintype K] [Nonempty K]

/-- The direct reduction has a single PRF advantage term and statistical
loss `qv / |T|`, with `qs + qv` total queries by `reduction_bounded`.

Derived here by adding the random-world bound to the absolute PRF gap.

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6, Exercise 6.2. -/
theorem game_le (F : K → M → T) (A : S → Forger M T) (qs qv : ℕ)
    (h : ∀ s, QueryBounded qs qv (A s)) :
    winProb (game F A) ≤ prfAdvantage F (fun s => reduction [] (A s)) +
      (qv : ℝ) / Fintype.card T := by
  rw [game_eq_prfReal]
  have hgap := le_abs_self (winProb (prfReal F (fun s => reduction [] (A s))) -
    winProb (prfRand (fun s => reduction [] (A s))))
  change _ ≤ prfAdvantage F (fun s => reduction [] (A s)) at hgap
  linarith [prfRand_reduction_le A qs qv h]

/-- For `n`-bit messages and tags, there is a distinguisher making at most
`qs + qv` queries with loss `qv / 2^n`. This bound includes `qv = 0` and
`n = 0`; no extra query checks a separate final candidate.

Source: Boneh and Shoup, <https://toc.cryptobook.us/book.pdf>, v0.6, Exercise 6.2. -/
theorem bitGame_le {n : ℕ} (F : K → (Fin n → Bool) → Fin n → Bool)
    (A : S → Forger (Fin n → Bool) (Fin n → Bool)) (qs qv : ℕ)
    (h : ∀ s, QueryBounded qs qv (A s)) :
    ∃ D : S → OracleComp (Fin n → Bool) (Fin n → Bool) Bool,
      (∀ s, FreeM.IsQueryBounded (qs + qv) (D s)) ∧
      winProb (game F A) ≤ prfAdvantage F D + (qv : ℝ) / (2 : ℝ) ^ n := by
  refine ⟨fun s => reduction [] (A s), fun s => reduction_bounded [] qs qv (A s) (h s), ?_⟩
  simpa [Fintype.card_fun] using game_le F A qs qv h

end Cslib.Crypto.PRF.VerificationMAC
