/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The state model and concrete instance are adapted from OpenAI's
`lean/OAI/Optimization/Tropical/TruffetModel.lean` at
`3344da59991ed94f9ba711217b29c1d760badfa6` (Apache License, Version 2.0).
See https://www.apache.org/licenses/LICENSE-2.0. The model uses Atlas imports and namespace;
the proof below is supplied here.

Source repository: https://github.com/openai/math
Authors: OpenAI (project attribution in lean/formalization.yaml).
The wanted proposition follows `lean/ComparatorChallenges/TruffetCounterexample.lean`
at the same revision. Neither source file supplies a copyright or author notice.
The source's `lean/LICENSE` names no copyright holder or authors:
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/LICENSE
-/

module

public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Ineq

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.MaxPlusElimination

noncomputable section

/-! # Two-column max-plus elimination state and its step rules

Coefficients live in `WithBot ℝ`, with a third coordinate that is not eliminated.
The transition and its preconditions apply to any state with two rows and two
eliminable columns, independently of the concrete execution below.
-/

abbrev Coeff := WithBot ℝ

abbrev Form := Fin 3 → Coeff

abbrev Var := Fin 2

abbrev RowIndex := Fin 2

def column (j : Var) : Fin 3 := ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩

def nullForm : Form := fun _ => ⊥

structure Row where
  lhs : Form
  rhs : Form

structure State where
  rows : RowIndex → Row
  cost : Form
  remaining : Var → Prop

def wellFormed (s : State) : Prop := ∀ j, ¬ s.remaining j →
  s.cost (column j) = ⊥ ∧ ∀ i,
    (s.rows i).lhs (column j) = ⊥ ∧ (s.rows i).rhs (column j) = ⊥

def eval (f : Form) (w : Fin 3 → ℝ) : Coeff :=
  max (f 0 + (w 0 : Coeff)) (max (f 1 + (w 1 : Coeff)) (f 2 + (w 2 : Coeff)))

def feasible (s : State) (w : Fin 3 → ℝ) : Prop :=
  ∀ i, eval (s.rows i).rhs w ≤ eval (s.rows i).lhs w

def lower (s : State) (i : RowIndex) (j : Var) : Prop :=
  (s.rows i).lhs (column j) ≠ ⊥ ∧
    (s.rows i).rhs (column j) < (s.rows i).lhs (column j)

def upper (s : State) (i : RowIndex) (j : Var) : Prop :=
  (s.rows i).rhs (column j) ≠ ⊥ ∧
    (s.rows i).lhs (column j) < (s.rows i).rhs (column j)

def dominating (s : State) (j : Var) : Prop :=
  s.remaining j ∧ (∃ i, lower s i j) ∧ ∃ i, upper s i j

def eligible (s : State) (i : RowIndex) (j : Var) : Prop :=
  s.remaining j ∧ lower s i j ∧ ((∃ k, dominating s k) → dominating s j)

def bounded (s : State) : Prop :=
  ∀ j, s.remaining j → (∃ i, lower s i j) ∨ ∃ i, upper s i j

def stop (s : State) : Prop := ∀ i, (s.rows i).rhs 2 ≤ (s.rows i).lhs 2

def switch (s : State) : Prop :=
  (∀ j, s.remaining j → s.cost (column j) = ⊥) ∧ ¬ stop s ∧
  (∃ j, s.remaining j) ∧
  (¬ ∃ i j, s.remaining j ∧ lower s i j) ∧
  ∃ i j, s.remaining j ∧ upper s i j

def failure (s : State) : Prop := ¬ stop s ∧
  ((¬ ∃ j, s.remaining j) ∨
   ((¬ ∃ i j, s.remaining j ∧ lower s i j) ∧
    (¬ ∃ i j, s.remaining j ∧ upper s i j)))

def lowerForm (s : State) (i : RowIndex) (j : Var) : Form := fun k =>
  if k = column j then ⊥ else
    (s.rows i).rhs k + ((-WithBot.unbotD 0 ((s.rows i).lhs (column j)) : ℝ) : Coeff)

def substitute (f : Form) (j : Var) (g : Form) : Form := fun k =>
  if k = column j then ⊥ else max (f k) (f (column j) + g k)

def cleanup (r : Row) : Row := by
  classical
  exact if ∀ k, r.rhs k ≤ r.lhs k then ⟨nullForm, nullForm⟩ else r

def advance (s : State) (i : RowIndex) (j : Var) : State where
  rows := fun r => cleanup ⟨substitute (s.rows r).lhs j (lowerForm s i j),
    substitute (s.rows r).rhs j (lowerForm s i j)⟩
  cost := substitute s.cost j (lowerForm s i j)
  remaining := fun k => s.remaining k ∧ k ≠ j

def ForcedSingletonStep (s s' : State) (i : RowIndex) (j : Var) : Prop :=
  wellFormed s ∧ wellFormed s' ∧
  bounded s ∧ ¬ stop s ∧ ¬ switch s ∧ ¬ failure s ∧
  (∀ r k, eligible s r k ↔ r = i ∧ k = j) ∧
  (∃ k, (substitute s.cost j (lowerForm s i j)) k ≠ ⊥) ∧
  s' = advance s i j

/-! ## Concrete two-step execution -/

def initial : State where
  rows := ![⟨![(0 : Coeff), 0, ⊥], ![⊥, ⊥, (0 : Coeff)]⟩,
    ⟨![(0 : Coeff), ⊥, ⊥], ![⊥, (1 : Coeff), ((-2 : ℝ) : Coeff)]⟩]
  cost := ![(0 : Coeff), ⊥, ⊥]
  remaining := fun _ => True

def middle : State where
  rows := ![⟨nullForm, nullForm⟩,
    ⟨![(0 : Coeff), ⊥, ⊥], ![⊥, ⊥, (1 : Coeff)]⟩]
  cost := ![(0 : Coeff), ⊥, ⊥]
  remaining := fun j => j = 0

def finalState : State where
  rows := fun _ => ⟨nullForm, nullForm⟩
  cost := ![⊥, ⊥, (1 : Coeff)]
  remaining := fun _ => False

def crossRowRestriction (s : State) : Prop :=
  ∀ i r : RowIndex, i ≠ r → ∀ α : ℝ, ∃ w : Fin 3 → ℝ,
    eval (s.rows i).lhs w < (α : Coeff) + eval (s.rows r).rhs w

def output : Fin 3 → ℝ := ![1, 0, 0]

def better : Fin 3 → ℝ := ![0, -1, 0]

private theorem column_zero : column 0 = 0 := rfl

private theorem column_one : column 1 = 1 := rfl

private theorem lowerForm_initial : lowerForm initial 0 1 = ![⊥, ⊥, 0] := by
  have h : WithBot.unbotD 0 (0 : Coeff) = 0 := rfl
  funext k
  fin_cases k <;> simp [lowerForm, initial, column_one, h]

private theorem lowerForm_middle : lowerForm middle 1 0 = ![⊥, ⊥, 1] := by
  have h : WithBot.unbotD 0 (0 : Coeff) = 0 := rfl
  funext k
  fin_cases k <;> simp [lowerForm, middle, column_zero, h]

private theorem neg_two_le_one : ((-2 : ℝ) : Coeff) ≤ 1 :=
  WithBot.coe_le_coe.mpr (by norm_num)

private theorem advance_initial : advance initial 0 1 = middle := by
  rw [advance, middle, State.mk.injEq, lowerForm_initial]
  refine ⟨?_, ?_, ?_⟩
  · funext r
    fin_cases r
    · rw [cleanup, ite_eq_left]
      · rfl
      · intro k
        fin_cases k <;> simp [substitute, initial, column_one]
    · rw [cleanup, ite_eq_right]
      · rw [Row.mk.injEq]
        constructor <;> funext k <;> fin_cases k <;>
          simp [substitute, initial, column_one, max_eq_right neg_two_le_one]
      · intro h
        have h₂ := h 2
        simp [substitute, initial, column_one, max_eq_right neg_two_le_one] at h₂
  · funext k
    fin_cases k <;> simp [substitute, initial, column_one]
  · funext j
    fin_cases j <;> simp [initial]

private theorem advance_middle : advance middle 1 0 = finalState := by
  rw [advance, finalState, State.mk.injEq, lowerForm_middle]
  refine ⟨?_, ?_, ?_⟩
  · funext r
    rw [cleanup, ite_eq_left]
    intro k
    fin_cases r <;> fin_cases k <;> simp [substitute, middle, column_zero, nullForm]
  · funext k
    fin_cases k <;> simp [substitute, middle, column_zero]
  · funext j
    simp [middle]

private theorem wellFormed_middle : wellFormed middle := by
  simp [wellFormed, middle, column_one, Fin.forall_fin_two, nullForm]

private theorem wellFormed_final : wellFormed finalState := by
  simp [wellFormed, finalState, column_zero, column_one, Fin.forall_fin_two, nullForm]

private theorem forced_initial : ForcedSingletonStep initial middle 0 1 := by
  refine ⟨by simp [wellFormed, initial], wellFormed_middle, ?_, ?_, ?_, ?_, ?_, ?_,
    advance_initial.symm⟩
  · simp [bounded, initial, lower, upper, Fin.forall_fin_two, Fin.exists_fin_two,
      column_zero, column_one, ← WithBot.coe_zero]
  · simp [stop, initial, Fin.forall_fin_two, ← WithBot.coe_zero]
  · simp [switch, initial, Fin.forall_fin_two, column_zero, ← WithBot.coe_zero]
  · simp [failure, initial, lower, Fin.exists_fin_two, column_zero, ← WithBot.coe_zero]
  · simp [eligible, dominating, initial, lower, upper, Fin.forall_fin_two, Fin.exists_fin_two,
      column_zero, column_one, ← WithBot.coe_zero, ← WithBot.coe_one]
  · exact ⟨0, by simp [substitute, initial, column_one]⟩

private theorem forced_middle : ForcedSingletonStep middle finalState 1 0 := by
  refine ⟨wellFormed_middle, wellFormed_final, ?_, ?_, ?_, ?_, ?_, ?_, advance_middle.symm⟩
  · simp [bounded, middle, lower, Fin.exists_fin_two, column_zero, ← WithBot.coe_zero]
  · simp [stop, middle, Fin.forall_fin_two, nullForm, ← WithBot.coe_one]
  · simp [switch, middle, column_zero, ← WithBot.coe_zero]
  · simp [failure, middle, lower, Fin.exists_fin_two, column_zero, ← WithBot.coe_zero]
  · simp [eligible, dominating, middle, lower, upper, Fin.forall_fin_two, Fin.exists_fin_two,
      column_zero, nullForm, ← WithBot.coe_zero]
  · refine ⟨2, ?_⟩
    rw [lowerForm_middle]
    simp [substitute, middle, column_zero]

private theorem crossRow_initial : crossRowRestriction initial := by
  intro i r hir α
  fin_cases i <;> fin_cases r
  · exact (hir rfl).elim
  · refine ⟨![α - 1, α - 1, 2], ?_⟩
    have hz : ((-2 : ℝ) : Coeff) + 2 = 0 := by
      change ((-2 + 2 : ℝ) : Coeff) = 0
      norm_num
    have h : (0 : Coeff) ≤ eval (initial.rows 1).rhs ![α - 1, α - 1, 2] := by
      unfold eval
      apply le_trans ?_ (le_max_right _ _)
      apply le_trans ?_ (le_max_right _ _)
      change (0 : Coeff) ≤ ((-2 : ℝ) : Coeff) + 2
      simp [hz]
    calc
      _ = ((α - 1 : ℝ) : Coeff) := by simp [eval, initial]
      _ < (α : Coeff) := WithBot.coe_lt_coe.mpr (sub_lt_self α (zero_lt_one' ℝ))
      _ = (α : Coeff) + 0 := (add_zero _).symm
      _ ≤ _ := add_le_add_right h _
  · exact ⟨![α - 1, 0, 0], by simp [eval, initial, ← WithBot.coe_zero, ← WithBot.coe_add]⟩
  · exact (hir rfl).elim

private theorem feasible_output : feasible initial output := by
  intro i
  fin_cases i <;>
    norm_num [eval, initial, output, ← WithBot.coe_add, max_le_iff]

private theorem feasible_better : feasible initial better := by
  intro i
  fin_cases i <;>
    norm_num [eval, initial, better, ← WithBot.coe_zero, ← WithBot.coe_add, max_le_iff]
  change ((1 + -1 : ℝ) : Coeff) ≤ ((0 : ℝ) : Coeff)
  norm_num [WithBot.coe_le_coe]

/-- **A forced two-step max-plus elimination returns a nonoptimal solution.**

Use triples of coefficients in $\mathbb R\cup\{-\infty\}$, evaluated at $w=(x,y,z)$ as
$E_f(w)=\max_k(f_k+w_k)$. A row $(l,r)$ requires $E_r(w)\le E_l(w)$. Initially the two rows are
$\max(x,y)\ge z$, $x\ge\max(y+1,z-2)$, the cost is $x$ and both variables $x,y$ remain; the third
coordinate is not eliminated. For either ordering of distinct rows $i,r$ and every real $\alpha$,
there is a real triple with $E_{l_i}(w)<\alpha+E_{r_r}(w)$.

For a remaining column $j$, row $i$ is a lower row if $l_{ij}$ is finite and $r_{ij}<l_{ij}$, and
upper if $r_{ij}$ is finite and $l_{ij}<r_{ij}$. A column is dominating when it has both. An
eligible pair uses a lower row for a remaining column, and must use a dominating column if one
exists. A state is well formed if eliminated coefficients are all $-\infty$, and bounded if each
remaining column has a lower or upper row. It stops when $r_{i2}\le l_{i2}$ for both rows. If not
stopped, failure means no remaining column or no lower or upper row on any remaining column. The
switch case is the nonstopped case with remaining columns all absent from the cost, no lower row on
them, and at least one upper row.

For an eligible pair form $g_j=-\infty$ and $g_k=r_{ik}-l_{ij}$ for $k\ne j$. Set coefficient $j$ of
each row-side and the cost to $-\infty$ after replacing each other coefficient $f_k$ by
$\max(f_k,f_j+g_k)$. Delete the column from the remaining set, and replace a row by two
all-$-\infty$ forms if its new right coefficients are componentwise at most its new left
coefficients.

The first eligible pair is uniquely row $0$, column $1$ (zero-based), yielding an empty row $0$, row
$1$ equal to $x\ge z+1$, cost $x$ and just $x$ remaining. The next pair is uniquely row $1$, column
$0$, yielding two empty rows, cost $z+1$ and no remaining columns; the stop condition holds. Both
steps start well formed and bounded, and start in none of stop, switch, or failure; they preserve
well-formedness and each has at least one finite substituted cost coefficient. With $z=0$,
reconstruction by the selected lower forms gives $(1,0,0)$, feasible in the initial rows and with
initial cost equal to the final cost there, namely $1$. The triple $(0,-1,0)$ is also feasible and
has initial cost $0$, one unit below that final cost.

Source: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TruffetCounterexample.lean#L8-L129
-/
theorem finite_execution_not_optimal :
    crossRowRestriction initial ∧
    ForcedSingletonStep initial middle 0 1 ∧
    ForcedSingletonStep middle finalState 1 0 ∧
    (¬ ∃ j, finalState.remaining j) ∧ stop finalState ∧
    feasible initial output ∧ feasible initial better ∧
    output 2 = 0 ∧ better 2 = 0 ∧
    (output 1 : Coeff) = eval (lowerForm initial 0 1) output ∧
    (output 0 : Coeff) = eval (lowerForm middle 1 0) output ∧
    eval initial.cost output = eval finalState.cost output ∧
    eval initial.cost better < eval finalState.cost output := by
  refine ⟨crossRow_initial, forced_initial, forced_middle, by simp [finalState],
    by simp [stop, finalState, nullForm], feasible_output, feasible_better, rfl, rfl,
    ?_, ?_, ?_, ?_⟩
  · rw [lowerForm_initial]
    simp [eval, output]
  · rw [lowerForm_middle]
    simp [eval, output]
  · simp [eval, initial, finalState, output]
  · simp [eval, initial, finalState, output, better]

end

end WantedExt.MaxPlusElimination
