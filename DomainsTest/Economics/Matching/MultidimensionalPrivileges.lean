/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Matching.MultidimensionalPrivileges
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for college admission with multidimensional privileges

* Binary values of privilege vectors.
* One program with two seats, one reserved for the privilege and one unreserved, and three
  students: two eligible for the privilege, with grades 2 and 1, and one not eligible, with grade 0.
  - The privileged student with the higher grade claiming no privilege ranks below the other
    privileged student, claiming it, at the reserved seat.
  - For the set of the three students' contracts, each claiming every privilege she is eligible
    for, the hypotheses of `not_exists_fair_legalistic` hold (they describe a violation of weakly
    disadvantaged minorities), so no choice function of the program is both fair and legalistic.
  - With the reserved seat filled first, the multidimensional privileges choice function is
    privilege monotonic.
-/

open Domains.Economics.Matching.MultidimensionalPrivileges MathlibExt.Order
  MathlibExt.GameTheory.Matching.Contracts

namespace DomainsTest.Economics.Matching.MultidimensionalPrivileges

example : Nat.ofBits (![true, false, true] : PrivilegeVector 3) = 5 := by decide

example : Nat.ofBits (![false, true, true] : PrivilegeVector 3) = 6 := by decide

-- The vector claiming the privilege, and the one claiming nothing.
private def priv : PrivilegeVector 1 := fun _ => true
private def none₀ : PrivilegeVector 1 := fun _ => false

-- The only strict preference here: the program above being unmatched.
private def prefProgram : StrictTotalOrder (Option Unit) where
  lt a b := a = some () ∧ b = none
  irrefl a h := by rw [h.1] at h; exact Option.some_ne_none () h.2
  trans h h' := by rw [h.2] at h'; exact absurd h'.1 (Option.some_ne_none ()).symm
  total {a b} hab := by
    rcases a with _ | ⟨⟨⟩⟩ <;> rcases b with _ | ⟨⟨⟩⟩
    · exact absurd rfl hab
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd rfl hab

-- Students `2` and `1` are eligible for the privilege; student `0` is not. Grades are `0, 1, 2`.
private def M : Problem (Fin 3) Unit 1 where
  grade _ s := ((s : ℕ) : ℝ)
  grade_injective _ _ _ h := Fin.ext (Nat.cast_injective h)
  privileges s := if s = 0 then none₀ else priv
  pref _ := prefProgram
  capacity _ := 2
  reserve _ _ := 1

private theorem grade_lt_iff (a b : Fin 3) : M.grade () a < M.grade () b ↔ (a : ℕ) < b := by
  show ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) ↔ _
  exact Nat.cast_lt

private theorem grade_le_iff (a b : Fin 3) : M.grade () a ≤ M.grade () b ↔ (a : ℕ) ≤ b := by
  show ((a : ℕ) : ℝ) ≤ ((b : ℕ) : ℝ) ↔ _
  exact Nat.cast_le

-- At the reserved seat, student `1` claiming the privilege ranks above student `2` claiming
-- nothing, although student `2` has the higher grade.
example : seatKey M () priv (2, (), none₀) < seatKey M () priv (1, (), priv) := by
  have h : ¬ priv ≤ none₀ := fun h => absurd (h 0) (by decide)
  unfold seatKey
  rw [Prod.Lex.toLex_lt_toLex]
  left
  show (if priv ≤ none₀ then 2 ^ 1 else Nat.ofBits none₀) <
    (if priv ≤ priv then 2 ^ 1 else Nat.ofBits priv)
  simp only [h, le_refl, ↓reduceIte]
  exact Nat.ofBits_lt_two_pow none₀

private def Y : Finset (Contract (Fin 3) Unit 1) := {(2, (), priv), (1, (), priv), (0, (), none₀)}

private theorem atProgramVector_Y_priv :
    atProgramVector Y () priv = {(2, (), priv), (1, (), priv)} := by decide

private theorem hcap : ∑ t, M.reserve () t = M.capacity () := by decide

-- No choice function of the program is fair and legalistically satisfies the objectives.
example : ¬ ∃ C : ChoiceFn (Contract (Fin 3) Unit 1),
    (collegeAdmissionPredicates M).IsChoiceFunction () C ∧
      (collegeAdmissionPredicates M).IsFairChoice () C ∧
      (collegeAdmissionPredicates M).IsLegalistic () C := by
  refine not_exists_fair_legalistic M () hcap (Y := Y) (t := priv) (t' := none₀)
    (s₀ := 1) (x' := (0, (), none₀)) (Y' := Y) (by decide) (by decide) ?_ ?_
    (by decide) ?_ ?_ (fun _ _ => rfl) (by unfold OnePerStudent; decide) ?_ (by decide)
    (by decide) ?_
  · rw [atProgramVector_Y_priv]
    decide
  · rw [atProgramVector_Y_priv]
    have : ((students ({(2, (), priv), (1, (), priv)} : Finset (Contract (Fin 3) Unit 1)))).filter
        (fun s => M.grade () 1 < M.grade () s) =
        (students ({(2, (), priv), (1, (), priv)} : Finset (Contract (Fin 3) Unit 1))).filter
          (fun s : Fin 3 => ((1 : Fin 3) : ℕ) < (s : ℕ)) :=
      Finset.filter_congr fun s _ => grade_lt_iff 1 s
    rw [this]
    decide
  · show M.grade () 0 < M.grade () 1
    rw [grade_lt_iff]
    decide
  · intro x hx
    rw [(collegeAdmissionPredicates M).mem_validContracts,
      (collegeAdmissionPredicates M).isValid_iff]
    fin_cases hx <;> decide
  · rw [atProgramVector_Y_priv]
    have : ({(2, (), priv), (1, (), priv)} : Finset (Contract (Fin 3) Unit 1)).filter
        (fun y => M.grade () 1 ≤ M.grade () y.1) =
        ({(2, (), priv), (1, (), priv)} : Finset (Contract (Fin 3) Unit 1)).filter
          (fun y => ((1 : Fin 3) : ℕ) ≤ (y.1 : ℕ)) :=
      Finset.filter_congr fun y _ => grade_le_iff 1 y.1
    rw [this]
    decide
  · intro t'' h1 h2
    exfalso
    rcases Bool.eq_false_or_eq_true (t'' 0) with h | h
    · exact h1 (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    · exact h2 (funext fun i => by rw [Subsingleton.elim i 0]; exact h)

-- The seats: the reserved seat first, then the unreserved seat.
private theorem hseats : ∀ t, [priv, none₀].count t = M.reserve () t := by decide

-- With these seats, the multidimensional privileges choice function is privilege monotonic.
example : (collegeAdmissionPredicates M).IsPrivilegeMonotonic ()
    (multidimensionalPrivilegesChoice M () [priv, none₀] hseats hcap).1 :=
  (multidimensionalPrivilegesChoice_privilegeMonotonic_fair M () _ hseats hcap).1

end DomainsTest.Economics.Matching.MultidimensionalPrivileges
