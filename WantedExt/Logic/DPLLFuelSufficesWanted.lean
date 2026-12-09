/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.SAT.DPLL.Solver

@[expose] public section

namespace Cslib.Algorithms.SAT.DPLL.FuelSufficesWanted

open Cslib.Logic.LegacyPL

/-- A restriction selected by a call with fuel `fuel + 1`, after its terminal tests.
The false split is evaluated only when the true split returns false. -/
def RecursiveChoice (fuel : Nat) (formula : CNF) (literal : Nat × Bool) : Prop :=
  formula.isEmpty = false ∧ formula.any List.isEmpty = false ∧
    (firstUnit formula = some literal ∨
      (firstUnit formula = none ∧ firstVariable formula = some literal.1 ∧
        (literal.2 = true ∨
          (literal.2 = false ∧
            decideWithFuel fuel (CNF.restrict (literal.1, true) formula) = false))))

/-- Calls reached from `dpll input`, indexed by the number of recursive edges from the root,
the remaining fuel, and the current formula. -/
def CallAtDepth (input : CNF) : Nat → Nat → CNF → Prop
  | 0, fuel, formula => fuel = input.vars.card ∧ formula = input
  | depth + 1, fuel, formula =>
      ∃ (parent : CNF) (literal : Nat × Bool),
        CallAtDepth input depth (fuel + 1) parent ∧
          RecursiveChoice fuel parent literal ∧ formula = CNF.restrict literal parent

/-- Fuel suffices for deterministic DPLL search. For the finite list representation of CNF,
the root has fuel equal to the number of distinct input variables. At depth `depth`, the fuel
is that number minus `depth`, bounds the remaining variables, and is positive whenever a
variable remains. Every branch has at most that many recursive edges. Each evaluated edge
restricts an occurring variable, strictly decreases the variable count, and consumes one fuel.
At zero fuel all clauses are empty: the answer is true exactly for no clauses and false exactly
when an empty clause occurs, agreeing with the positive-fuel terminal tests.

Source: ATLAS, "Fuel suffices for deterministic DPLL search"; M. Fredrikson,
[Satisfiability & DPLL](https://www.cs.cmu.edu/~15414/s21/s20/lectures/13-dpll.pdf),
Lecture 13, §3 (termination) and §5 (DPLL), together with `decideWithFuel`, `dpll`, and
`CNF.card_vars_restrict_lt`. -/
public theorem_wanted fuel_suffices (input : CNF) :
    dpll input = decideWithFuel input.vars.card input ∧
    CallAtDepth input 0 input.vars.card input ∧
    (∀ (depth fuel : Nat) (formula : CNF), CallAtDepth input depth fuel formula →
      depth ≤ input.vars.card ∧
      fuel = input.vars.card - depth ∧
      formula.vars.card ≤ input.vars.card - depth ∧
      (0 < formula.vars.card → 0 < fuel) ∧
      (fuel = 0 →
        (∀ clause ∈ formula, clause = []) ∧
        (decideWithFuel 0 formula = true ↔ formula = []) ∧
        (decideWithFuel 0 formula = false ↔ ([] : CNFClause) ∈ formula) ∧
        (∀ extraFuel : Nat,
          decideWithFuel 0 formula = decideWithFuel (extraFuel + 1) formula))) ∧
    (∀ (depth fuel : Nat) (formula : CNF) (literal : Nat × Bool),
      CallAtDepth input depth (fuel + 1) formula → RecursiveChoice fuel formula literal →
        literal.1 ∈ formula.vars ∧
        (CNF.restrict literal formula).vars.card < formula.vars.card ∧
        (CNF.restrict literal formula).vars.card ≤ fuel ∧
        CallAtDepth input (depth + 1) fuel (CNF.restrict literal formula))

end Cslib.Algorithms.SAT.DPLL.FuelSufficesWanted
