/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupKnapsack
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Algebra.Group.Basic

/-!
# Eliminating a fresh variable from an exponent equation

A variable occurring exactly once in the system can be solved separately. If the equation
has evaluated prefix `a` and suffix `b`, the pivot factor must be `a⁻¹ * b⁻¹`, in that
order. The remaining equations are unchanged; the residual condition is that this element
is a natural power of the pivot base. If all elements are such powers, the equation can be
removed entirely.
-/

@[expose] public section

namespace GroupKnapsack

variable {G ι : Type*} [Group G]

/-- A word avoids a variable when it has no powered factor with that name. -/
def ExponentWordAvoids (pivot : ι) (word : List (ExponentFactor G ι)) : Prop :=
  ∀ base : G, ExponentFactor.pow base pivot ∉ word

/-- Changing only an avoided variable leaves every factor, and hence the ordered product,
unchanged. -/
theorem exponentWordProduct_eq_of_avoids {pivot : ι} {word : List (ExponentFactor G ι)}
    (avoids : ExponentWordAvoids pivot word) {x y : ι → ℕ} (agree : ∀ i, i ≠ pivot → x i = y i) :
    (word.map (ExponentFactor.eval x)).prod = (word.map (ExponentFactor.eval y)).prod := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro f hf
  cases f with
  | const g => rfl
  | pow g i =>
    have hne : i ≠ pivot := fun h => avoids g (h ▸ hf)
    exact congrArg (fun n : ℕ => g ^ n) (agree i hne)

private theorem mul_middle_eq_one_iff (a b c : G) : a * b * c = 1 ↔ b = a⁻¹ * c⁻¹ := by
  constructor
  · intro h
    simpa [mul_assoc] using congrArg (fun g : G => a⁻¹ * g * c⁻¹) h
  · intro h
    rw [h]
    simp

/-- Isolate one factor without changing the order of the two inverse products. -/
theorem exponentPivotWord_iff (x : ι → ℕ) (pivot : ι) (base : G)
    (before after : List (ExponentFactor G ι)) :
    ((before ++ ExponentFactor.pow base pivot :: after).map (ExponentFactor.eval x)).prod = 1 ↔
      base ^ x pivot = (before.map (ExponentFactor.eval x)).prod⁻¹ *
        (after.map (ExponentFactor.eval x)).prod⁻¹ := by
  simpa only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    ExponentFactor.eval, mul_assoc] using
    mul_middle_eq_one_iff (before.map (ExponentFactor.eval x)).prod (base ^ x pivot)
      (after.map (ExponentFactor.eval x)).prod

/-- If the pivot is absent everywhere except the displayed factor, solve the remaining
equations with one assignment, then solve just a power equation for the pivot. -/
theorem exponentSystemSolvable_cons_pivot_iff (pivot : ι) (base : G)
    (before after : List (ExponentFactor G ι)) (rest : List (List (ExponentFactor G ι)))
    (hBefore : ExponentWordAvoids pivot before) (hAfter : ExponentWordAvoids pivot after)
    (hRest : ∀ e ∈ rest, ExponentWordAvoids pivot e) :
    ExponentSystemSolvable ((before ++ ExponentFactor.pow base pivot :: after) :: rest) ↔
      ∃ x : ι → ℕ, (∀ e ∈ rest, (e.map (ExponentFactor.eval x)).prod = 1) ∧
        ∃ n : ℕ, base ^ n = (before.map (ExponentFactor.eval x)).prod⁻¹ *
          (after.map (ExponentFactor.eval x)).prod⁻¹ := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun e he => hx e (List.mem_cons_of_mem _ he), x pivot, ?_⟩
    exact (exponentPivotWord_iff x pivot base before after).mp (hx _ (by simp))
  · rintro ⟨x, hx, n, hn⟩
    classical
    let y (i : ι) : ℕ := if i = pivot then n else x i
    have agree : ∀ i, i ≠ pivot → y i = x i := fun i hi => by simp [y, hi]
    refine ⟨y, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · apply (exponentPivotWord_iff y pivot base before after).mpr
      rw [exponentWordProduct_eq_of_avoids hBefore agree,
        exponentWordProduct_eq_of_avoids hAfter agree]
      simpa only [y, ite_eq_left rfl] using hn
    · exact (exponentWordProduct_eq_of_avoids (hRest e he) agree).trans (hx e he)

/-- When every element is a natural power of the pivot base, the equation with a fresh
pivot can be dropped outright. This does not assert that arbitrary bases have this property. -/
theorem exponentSystemSolvable_drop_pivot (pivot : ι) (base : G)
    (before after : List (ExponentFactor G ι)) (rest : List (List (ExponentFactor G ι)))
    (hBefore : ExponentWordAvoids pivot before) (hAfter : ExponentWordAvoids pivot after)
    (hRest : ∀ e ∈ rest, ExponentWordAvoids pivot e)
    (onto : Function.Surjective (fun n : ℕ => base ^ n)) :
    ExponentSystemSolvable ((before ++ ExponentFactor.pow base pivot :: after) :: rest) ↔
      ExponentSystemSolvable rest := by
  rw [exponentSystemSolvable_cons_pivot_iff pivot base before after rest hBefore hAfter hRest]
  exact ⟨fun ⟨x, hx, _⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx, onto _⟩⟩

end GroupKnapsack
