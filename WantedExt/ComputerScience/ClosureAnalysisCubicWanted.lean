/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.ZeroCFA.Solver
public import CSLibExt.Languages.StaticAnalysis.WorkList
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

set_option autoImplicit false

namespace Cslib.Languages.LambdaCalculus.ZeroCFA

namespace CubicCost

/-- A solver state together with the accumulated charge in the indexed unit-cost model.
Solution and successor lists enumerate sets whose membership tables support constant-time
lookup and insertion; pending lists and the work-list support constant-time cons and removal.
The charge models these operations, rather than Lean's list-membership implementation. -/
abbrev Execution (T V : Type*) := SolverState T V × ℕ

/-- **Charged fold.** `fold step r xs` applies `step` to the solver state and each entry of `xs`
in order, starting from `r`; each entry adds `1` plus the charge that `step` returns. -/
def fold {T V A : Type*} (step : SolverState T V → A → Execution T V)
    (r : Execution T V) (xs : List A) : Execution T V :=
  xs.foldl (fun r a => let q := step r.1 a; (q.1, r.2 + 1 + q.2)) r

/-- **Charged token insertion.** `addToken s t x` returns `s.addToken t x`, which adds `t` to
`x.sol` and `(t, x)` to the work-list unless `t` is already in `x.sol`. The charge is `1` when
`t` is already in `x.sol` (one membership test) and `5` otherwise (the test and the updates of
the membership table, the enumeration and the work-list). -/
def addToken {T V : Type*} [DecidableEq T] [DecidableEq V]
    (s : SolverState T V) (t : T) (x : V) : Execution T V :=
  (s.addToken t x, if t ∈ s.sol x then 1 else 5)

/-- **Charged edge insertion.** `addEdge s x y` tests whether `x ≠ y` and `y` is not yet a
successor of `x`. If so, it adds `y` to the successors of `x`, starting from charge `4`, and
then adds every token of `x.sol` to `y` with `addToken`, charged as a `fold`. Otherwise it
returns `s` with charge `2`. -/
def addEdge {T V : Type*} [DecidableEq T] [DecidableEq V]
    (s : SolverState T V) (x y : V) : Execution T V :=
  if x ≠ y ∧ y ∉ s.succ x then
    fold (fun s t => addToken s t y)
      ({ s with succ := Function.update s.succ x (y :: s.succ x) }, 4) (s.sol x)
  else (s, 2)

/-- **Charged propagation step.** For the pair `(t, x)` removed from the work-list,
`propagateStep s t x` calls `addEdge` for every pending pair `(y, z)` of `x.cond(t)`, starting
from charge `2`, and then adds `t` to every successor of `x` with `addToken`, both charged as
`fold`s. -/
def propagateStep {T V : Type*} [DecidableEq T] [DecidableEq V]
    (s : SolverState T V) (t : T) (x : V) : Execution T V :=
  let r := fold (fun s p => addEdge s p.1 p.2) (s, 2) (s.cond x t)
  fold (fun s y => addToken s t y) r (r.1.succ x)

/-- **Charged propagation with fuel.** `propagate n r` runs at most `n` iterations of the
propagation loop. While the work-list is nonempty and fuel remains, it removes the first pair
`(t, x)`, performs `propagateStep` and adds `3` plus the step's charge. It stops, adding `1`,
when the work-list is empty or the fuel is exhausted; in the second case the work-list may be
nonempty. -/
def propagate {T V : Type*} [DecidableEq T] [DecidableEq V] :
    ℕ → Execution T V → Execution T V
  | 0, r => (r.1, r.2 + 1)
  | n + 1, r =>
    match r.1.work with
    | [] => (r.1, r.2 + 1)
    | (t, x) :: w =>
      let q := propagateStep { r.1 with work := w } t x
      propagate n (q.1, r.2 + 3 + q.2)

/-- **Charged processing of a constraint.** For `mem t x`, `process n s` adds `t` to `x` with
`addToken`, adds `1` and propagates with fuel `n`. For `cond t x y z`, if `t ∈ x.sol`, it calls
`addEdge s y z`, adds `2` and propagates with fuel `n`; otherwise it stores `(y, z)` in
`x.cond(t)` with charge `6`. -/
def process {T V : Type*} [DecidableEq T] [DecidableEq V]
    (n : ℕ) (s : SolverState T V) : Constraint T V → Execution T V
  | .mem t x =>
    let q := addToken s t x
    propagate n (q.1, q.2 + 1)
  | .cond t x y z =>
    if t ∈ s.sol x then
      let q := addEdge s y z
      propagate n (q.1, q.2 + 2)
    else
      ({ s with cond := (Function.update s.cond x
          (Function.update (s.cond x) t ((y, z) :: s.cond x t))) }, 6)

/-- The finite set of tokens mentioned by the input. -/
def tokens {T V : Type*} [DecidableEq T] (cs : List (Constraint T V)) : Finset T :=
  (cs.map fun c => match c with
    | .mem t _ => t
    | .cond t _ _ _ => t).toFinset

/-- The finite set of variables mentioned by the input. -/
def vars {T V : Type*} [DecidableEq V] (cs : List (Constraint T V)) : Finset V :=
  (cs.flatMap Constraint.vars).toFinset

/-- **Running the charged solver.** `run cs` processes the constraints of `cs` in order from
`SolverState.init` with `process (fuel cs)`, charged as a `fold`. It starts from the
initialization charge `1 + v * v + 2 * t * v + v`, for the successor table, the solution and
pending-list tables, and variable headers for the input's indexed identifiers, where `t` and
`v` count the tokens and variables of `cs`. At the end it adds `v` plus the total length of
the solution lists of those variables (the final enumeration). The support sets specify
table dimensions; their mathematical construction by `toFinset` is not an executed
preprocessing algorithm. -/
def run {T V : Type*} [DecidableEq T] [DecidableEq V]
    (cs : List (Constraint T V)) : Execution T V :=
  let t := (tokens cs).card
  let v := (vars cs).card
  let r := fold (process (fuel cs)) (SolverState.init, 1 + v * v + 2 * t * v + v) cs
  (r.1, r.2 + v + (vars cs).sum (fun x => (r.1.sol x).length))

end CubicCost

/-- **Closure analysis and the cubic algorithm.** Solutions of finite membership and conditional
inclusion constraints are closed under arbitrary pointwise intersections and have a unique
least solution. The charged graph-and-pending-constraints solver refines `SolverState.run`,
finishes with no pending propagation work and returns that least solution. There is a uniform
constant bounding its indexed unit-cost charge by
`C * (m + (t + 1) * (v + 1)^2)`, including input processing and initialization, where `m` is
input length and `t,v` count the tokens and variables mentioned in it. Keeping `m` explicit
accounts for repeated constraints. Thus linear token/variable counts and at most quadratic
input length give cubic time, as for program-generated closure constraints.

For every untyped program with distinct binders, distinct node labels identify syntax nodes;
no closedness assumption is imposed. Its constraints are exactly abstraction-token membership
and the two conditional inclusions for argument and body-result flow. The same solver returns
their least solution with charge at most `C * n^3`, where `n = P.subterms.length`. Labelled
syntax is only a representation of the source's syntax tree. `CubicCost` uses constant-time
indexed membership tables and updates, not the execution time of Lean's functional lists.

Source: A. Møller and M. I. Schwartzbach, *Static Program Analysis*, Aarhus University,
§10.1 (closure analysis) and §10.2 (the cubic algorithm and Exercise 10.2),
https://cs.au.dk/~amoeller/spa/. -/
theorem_wanted closureAnalysis_cubic :
    ∃ C : ℕ, 0 < C ∧
      (∀ {T V : Type*} [DecidableEq T] [DecidableEq V] (cs : List (Constraint T V)),
        (∀ S : Set (V → Set T), (∀ σ ∈ S, IsSolution cs σ) →
          IsSolution cs (fun x => ⋂₀ ((fun σ => σ x) '' S))) ∧
        (∃! σ : V → Set T, IsLeast {σ | IsSolution cs σ} σ) ∧
        (CubicCost.run cs).1 = SolverState.run (fuel cs) cs ∧
        (CubicCost.run cs).1.work = [] ∧
        (∀ x, {t | t ∈ (CubicCost.run cs).1.sol x} = leastSolution cs x) ∧
        IsLeast {σ | IsSolution cs σ} (fun x => {t | t ∈ (CubicCost.run cs).1.sol x}) ∧
        (CubicCost.run cs).2 ≤
          C * (cs.length + ((CubicCost.tokens cs).card + 1) *
            ((CubicCost.vars cs).card + 1) ^ 2)) ∧
      (∀ {Var Lab : Type*} [DecidableEq Var] [DecidableEq Lab] (P : Tm Var Lab),
        P.WellLabelled → P.UniqueBinders →
        (∀ σ : Tok Var Lab → Set Lab, IsSolution (constraints P) σ ↔
          (∀ x b l, Tm.lam x b l ∈ P.subterms → l ∈ σ (.node l)) ∧
          (∀ e₁ e₂ l x b l', Tm.app e₁ e₂ l ∈ P.subterms →
            Tm.lam x b l' ∈ P.subterms → l' ∈ σ e₁.tok →
            σ e₂.tok ⊆ σ (.var x) ∧ σ b.tok ⊆ σ (.node l))) ∧
        IsLeast {σ | IsSolution (constraints P) σ}
          (fun x => {l | l ∈ (CubicCost.run (constraints P)).1.sol x}) ∧
        (∀ x, {l | l ∈ (CubicCost.run (constraints P)).1.sol x} =
          leastSolution (constraints P) x) ∧
        (CubicCost.run (constraints P)).2 ≤ C * P.subterms.length ^ 3)

end Cslib.Languages.LambdaCalculus.ZeroCFA
