/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupKnapsack
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Fin

/-!
# Finite search for shared-variable exponent systems

A common positive period for the powered bases lets us reduce one assignment modulo that
period. The same residue is used wherever a variable occurs, including across different
equations. For a finite group its cardinality gives such a period; when the variable type is
finite, an exhaustive Boolean check on the bounded assignments is sound and complete.
-/

@[expose] public section

namespace GroupKnapsack

variable {G ι : Type*} [Group G]

/-- A common period needs to hold only for bases in powered factors of the system. -/
def IsExponentSystemPeriod (equations : List (List (ExponentFactor G ι))) (p : ℕ) : Prop :=
  ∀ e ∈ equations, ∀ g i, ExponentFactor.pow g i ∈ e → g ^ p = 1

private theorem pow_mod_common_period {g : G} {p : ℕ} (h : g ^ p = 1) (n : ℕ) :
    g ^ (n % p) = g ^ n := by
  calc
    g ^ (n % p) = g ^ (n % p) * (g ^ p) ^ (n / p) := by rw [h, one_pow, mul_one]
    _ = g ^ (n % p + p * (n / p)) := by rw [pow_add, pow_mul]
    _ = g ^ n := congrArg (fun k : ℕ => g ^ k) (Nat.mod_add_div n p)

/-- Reducing all exponents modulo a common period preserves each factor, hence also each
ordered product. No commutativity of the group is needed. -/
theorem exponentProduct_mod_eq {equations : List (List (ExponentFactor G ι))} {p : ℕ}
    (period : IsExponentSystemPeriod equations p) (x : ι → ℕ) {e : List (ExponentFactor G ι)}
    (he : e ∈ equations) :
    (e.map (ExponentFactor.eval (fun i => x i % p))).prod =
      (e.map (ExponentFactor.eval x)).prod := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro f hf
  cases f with
  | const g => rfl
  | pow g i => exact pow_mod_common_period (period e he g i hf) (x i)

/-- A shared assignment exists exactly when one exists with every value below the period. -/
theorem exponentSystemSolvable_iff_bounded (equations : List (List (ExponentFactor G ι)))
    (p : ℕ) (positive : 0 < p) (period : IsExponentSystemPeriod equations p) :
    ExponentSystemSolvable equations ↔ ∃ x : ι → Fin p,
      ∀ e ∈ equations, (e.map (ExponentFactor.eval (fun i => (x i).val))).prod = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => ⟨x i % p, Nat.mod_lt _ positive⟩, fun e he =>
      (exponentProduct_mod_eq period x he).trans (hx e he)⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun i => (x i).val, hx⟩

/-- In a finite group the cardinality is a common period, by the order-of-element law. -/
theorem isExponentSystemPeriod_card [Fintype G] (equations : List (List (ExponentFactor G ι))) :
    IsExponentSystemPeriod equations (Fintype.card G) := by
  intro e he g i hi
  exact pow_card_eq_one

/-- Test the finite product of residue choices against all the equations simultaneously. -/
def exponentSystemSearch [Fintype ι] [DecidableEq ι] [DecidableEq G] (p : ℕ)
    (equations : List (List (ExponentFactor G ι))) : Bool :=
  decide (∃ x : ι → Fin p, equations.all (fun e =>
    decide ((e.map (ExponentFactor.eval (fun i => (x i).val))).prod = 1)) = true)

/-- The bounded Boolean checker decides solvability under its common-period hypothesis. -/
theorem exponentSystemSearch_eq_true_iff [Fintype ι] [DecidableEq ι] [DecidableEq G]
    (equations : List (List (ExponentFactor G ι))) (p : ℕ) (positive : 0 < p)
    (period : IsExponentSystemPeriod equations p) :
    exponentSystemSearch p equations = true ↔ ExponentSystemSolvable equations := by
  rw [exponentSystemSolvable_iff_bounded equations p positive period]
  simp only [exponentSystemSearch, decide_eq_true_eq, List.all_eq_true]

/-- A finite group and finitely many variable names give a complete finite search. -/
theorem exponentSystemSearch_card_eq_true_iff [Fintype G] [DecidableEq G]
    [Fintype ι] [DecidableEq ι] (equations : List (List (ExponentFactor G ι))) :
    exponentSystemSearch (Fintype.card G) equations = true ↔ ExponentSystemSolvable equations :=
  exponentSystemSearch_eq_true_iff equations _ Fintype.card_pos
    (isExponentSystemPeriod_card equations)

end GroupKnapsack
