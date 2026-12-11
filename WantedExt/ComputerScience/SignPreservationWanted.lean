/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Set.Finite.List

@[expose] public section

set_option autoImplicit false

namespace SignPreservation

open scoped BigOperators

/-- A placement and the signs removed immediately before it; `true` denotes plus. -/
structure Round (n : ℕ) where
  cell : Fin n
  removed : Finset (Fin n)
  sign : Bool
  deriving DecidableEq, Fintype

/-- The board after removing the chosen subset and placing the new sign. -/
def step {n : ℕ} (b : Fin n → Option Bool) (r : Round n) : Fin n → Option Bool :=
  fun i => if i = r.cell then some r.sign else if i ∈ r.removed then none else b i

/-- The board after a history `h`: start from the board with every cell empty and apply the
rounds of `h` in order, each emptying its removed cells and then placing its sign. -/
def board {n : ℕ} (h : List (Round n)) : Fin n → Option Bool :=
  h.foldl step (fun _ => none)

/-- Minus signs strictly to the left and plus signs strictly to the right. -/
def eligible {n : ℕ} (h : List (Round n)) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    (i < j ∧ board h i = some false) ∨ (j < i ∧ board h i = some true)

/-- Full observed histories, bounded by the round limit. -/
abbrev History (n s : ℕ) := {h : List (Round n) // h.length ≤ s}

noncomputable instance (n s : ℕ) : Fintype (History n s) :=
  (List.finite_length_le (Round n) s).fintype

/-- `none` stops; otherwise select an empty cell. In the original game it must be unused. -/
def PointerStrategy (n s : ℕ) (original : Bool) :=
  {p : History n s → Option (Fin n) //
    ∀ (h : History n s) (j : Fin n), p h = some j →
      board h.val j = none ∧ (original = true → ∀ r ∈ h.val, j ≠ r.cell)}

/-- The labeler observes the history and the selected cell, then chooses which eligible signs
to remove (minus signs strictly to the left of the selected cell and plus signs strictly to
its right, on the board after the history) and the sign to place. In the original game it
removes every eligible sign. -/
def LabelerStrategy (n s : ℕ) (original : Bool) :=
  {l : History n s → Fin n → Finset (Fin n) × Bool //
    ∀ (h : History n s) (j : Fin n),
      (l h j).1 ⊆ eligible h.val j ∧
        (original = true → (l h j).1 = eligible h.val j)}

noncomputable instance (n s : ℕ) (original : Bool) :
    Fintype (PointerStrategy n s original) := by
  unfold PointerStrategy
  exact Fintype.ofFinite _

noncomputable instance (n s : ℕ) (original : Bool) :
    Fintype (LabelerStrategy n s original) := by
  unfold LabelerStrategy
  exact Fintype.ofFinite _

-- Appending a round to a history with budget left uses one round of the remaining budget.
theorem append_length_add_le {n s k : ℕ} (h : List (Round n)) (r : Round n)
    (hk : h.length + (k + 1) ≤ s) : (h ++ [r]).length + k ≤ s := by
  rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 k]
  exact hk

-- Appending a round to a history with budget left keeps it within the round limit.
theorem append_length_le {n s k : ℕ} (h : List (Round n)) (r : Round n)
    (hk : h.length + (k + 1) ≤ s) : (h ++ [r]).length ≤ s :=
  Nat.le_trans (Nat.le_add_right _ k) (append_length_add_le h r hk)

/-- Play sequentially until the pointer stops or the remaining round budget is exhausted. -/
def play {n s : ℕ} {original : Bool}
    (p : PointerStrategy n s original) (l : LabelerStrategy n s original) :
    (k : ℕ) → (h : History n s) → h.val.length + k ≤ s → History n s
  | 0, h, _ => h
  | k + 1, h, hk =>
    match p.val h with
    | none => h
    | some j =>
      let r : Round n := ⟨j, (l.val h j).1, (l.val h j).2⟩
      let h' : History n s := ⟨h.val ++ [r], append_length_le h.val r hk⟩
      play p l k h' (append_length_add_le h.val r hk)

/-- The terminal history from the empty board with budget `s`, including zero budgets. -/
def outcome {n s : ℕ} {original : Bool}
    (p : PointerStrategy n s original) (l : LabelerStrategy n s original) : History n s :=
  play p l s ⟨[], Nat.zero_le s⟩ (Nat.le_of_eq (Nat.zero_add s))

/-- Terminal payoff is the number of occupied cells. -/
def payoff {n s : ℕ} {original : Bool}
    (p : PointerStrategy n s original) (l : LabelerStrategy n s original) : ℕ :=
  (Finset.univ.filter fun i => (board (outcome p l).val i).isSome).card

/-- Expected terminal payoff for independent random choices of complete legal strategies. -/
noncomputable def expected {n s : ℕ} {original : Bool}
    (p : Convexity.StdSimplex ℝ (PointerStrategy n s original))
    (l : Convexity.StdSimplex ℝ (LabelerStrategy n s original)) : ℝ :=
  ∑ a, ∑ b, p.weights a * l.weights b * (payoff a b : ℝ)

/-- The pointer's maximin expected payoff in SPR, with reuse and optional removal. -/
noncomputable def opt (n s : ℕ) : ℝ :=
  ⨆ p : Convexity.StdSimplex ℝ (PointerStrategy n s false),
    ⨅ l : Convexity.StdSimplex ℝ (LabelerStrategy n s false), expected p l

/-- Preservation of an individual placement means that no later move removes it. -/
def Preserved {n : ℕ} (h : List (Round n)) (i : Fin h.length) : Prop :=
  ∀ r ∈ h.drop (i.val + 1), (h.get i).cell ∉ r.removed

/-- **The sign-preservation game with reuse.** On `n` ordered cells, the pointer may stop or
select an empty cell for at most `s` rounds. Knowing that cell, the labeler may remove any subset
of the eligible signs and then places either sign. Both players may randomize: `opt n s` is
attained by strategies maximizing and minimizing the expected number of terminal signs.
Mixed strategies are distributions over full contingent plans, including the observed removals.
Cells `0, …, n - 1` represent the ordered cells `1, …, n`.

With both original-game restrictions (no cell selected twice, and every eligible sign removed),
a plus placement survives exactly when every later placement is strictly to its right; a minus
placement survives exactly when every later placement is strictly to its left.

Upper bounds on `opt n n` give forecasters with small ℓ₁ calibration error, and lower bounds
on `opt n (n^α)` give minimax calibration lower bounds. These qualitative applications motivate
the definition; no quantitative calibration theorem is asserted here.

Sources: M. Qiao and G. Valiant, *Stronger Calibration Lower Bounds via Sidestepping*,
STOC 2021, arXiv:2012.03454; Y. Dagan, C. Daskalakis, M. Fishelson, N. Golowich,
R. Kleinberg and P. Okoroafor, *Breaking the T^{2/3} Barrier for Sequential Calibration*,
STOC 2025, arXiv:2406.13668. -/
theorem_wanted signPreservation (n s : ℕ) :
    (∃ (p : Convexity.StdSimplex ℝ (PointerStrategy n s false))
        (l : Convexity.StdSimplex ℝ (LabelerStrategy n s false)),
      expected p l = opt n s ∧
      (∀ p' : Convexity.StdSimplex ℝ (PointerStrategy n s false),
        expected p' l ≤ opt n s) ∧
      ∀ l' : Convexity.StdSimplex ℝ (LabelerStrategy n s false),
        opt n s ≤ expected p l') ∧
    (∀ (p : PointerStrategy n s true) (l : LabelerStrategy n s true),
      let h := (outcome p l).val
      ∀ i : Fin h.length, Preserved h i ↔
        ∀ k : Fin h.length, i < k →
          if (h.get i).sign = true then (h.get i).cell < (h.get k).cell
          else (h.get k).cell < (h.get i).cell)

end SignPreservation
