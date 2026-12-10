/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.ZeroCFA.CubicCost
public import CSLibExt.Languages.LambdaCalculus.ZeroCFA.Solver
public import CSLibExt.Languages.StaticAnalysis.WorkList
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

set_option autoImplicit false

namespace Cslib.Languages.LambdaCalculus.ZeroCFA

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
