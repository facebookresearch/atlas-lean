/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.ZeroCFA.Syntax
public import Mathlib.Order.FixedPoints

/-!
# Closure-analysis constraints and their least solution

Closure analysis (0-CFA) approximates, for every node of a program, the set of abstractions the
node may evaluate to. Following Møller and Schwartzbach, *Static Program Analysis*, February 2022
edition, §9.1–9.2 (§10.1–10.2 in later editions), it is a system of constraints over finite sets
of tokens:

* `Constraint T V` has the two forms `mem t x`, read as `t ∈ x`, and `cond t x y z`, read as
  `t ∈ x ⟹ y ⊆ z`, over tokens `T` and constraint variables `V`.
* `IsSolution cs σ` says that the assignment `σ : V → Set T` satisfies every constraint of `cs`.
  `consequence cs` is the monotone map of one round of the constraints, whose prefixed points
  are the solutions (`isSolution_iff_consequence_le`).
* `leastSolution cs` is the least fixed point of `consequence cs` in the complete lattice of
  assignments: it solves `cs` (`isSolution_leastSolution`) and lies below every solution
  (`leastSolution_le`), by Tarski's fixed-point theorem (*Static Program Analysis*, October 2026
  edition, §6.1; for lattices of finite height, Kleene's theorem in §4.4).
* For a labelled program `P`, the tokens are the labels of its abstractions and the constraint
  variables are `Tok Var Lab`: one variable `var x` for each name, shared by its binder and its
  occurrences, and one variable `node l` for each abstraction and application labelled `l`
  (`Tm.tok`). `constraints P` lists the constraints of §9.1: `mem l (node l)` for every
  abstraction labelled `l`, and, for every application `app e₁ e₂ l` and every abstraction
  `lam x b l'` of `P`, the constraints `cond l' e₁.tok e₂.tok (var x)` and
  `cond l' e₁.tok b.tok (node l)` (`mem_constraints_iff`).

## References

* A. Møller and M. I. Schwartzbach, *Static Program Analysis*, Aarhus University, February 2022
  edition, §9.1 *Closure Analysis for the λ-calculus* and §9.2 *The Cubic Algorithm* (§10.1 and
  §10.2 in later editions).
* G. A. Kildall, *A unified approach to global program optimization*, POPL 1973, pp. 194–206.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.ZeroCFA

universe u v

/-- **Constraints over tokens.** A constraint over tokens `T` and constraint variables `V` is a
membership `mem t x`, read as `t ∈ x`, or a conditional inclusion `cond t x y z`, read as
`t ∈ x ⟹ y ⊆ z` (Møller and Schwartzbach, *Static Program Analysis*, §9.2). -/
inductive Constraint (T : Type u) (V : Type v) : Type (max u v) where
  /-- The token `t` belongs to the variable `x`. -/
  | mem (t : T) (x : V)
  /-- If the token `t` belongs to the variable `x`, then `y` is included in `z`. -/
  | cond (t : T) (x y z : V)
  deriving DecidableEq

/-- **Satisfaction of a constraint.** An assignment `σ` of sets of tokens to constraint variables
satisfies `mem t x` when `t ∈ σ x`, and satisfies `cond t x y z` when `t ∈ σ x` implies
`σ y ⊆ σ z`. -/
def Constraint.Holds {T : Type u} {V : Type v} (σ : V → Set T) : Constraint T V → Prop
  | .mem t x => t ∈ σ x
  | .cond t x y z => t ∈ σ x → σ y ⊆ σ z

/-- **Solutions of a constraint list.** An assignment `σ` solves the list of constraints `cs`
when it satisfies every constraint of `cs`. -/
def IsSolution {T : Type u} {V : Type v} (cs : List (Constraint T V)) (σ : V → Set T) : Prop :=
  ∀ c ∈ cs, c.Holds σ

/-- **The tokens forced into a variable.** Given an assignment `σ`, the constraints `cs` force
the token `t` into the variable `x` when `cs` contains `mem t x`, or when `cs` contains some
`cond t' x' y x` with `t' ∈ σ x'` and `t ∈ σ y`. -/
def forced {T : Type u} {V : Type v} (cs : List (Constraint T V)) (σ : V → Set T) (x : V) :
    Set T :=
  {t | Constraint.mem t x ∈ cs} ∪
    {t | ∃ t' x' y, Constraint.cond t' x' y x ∈ cs ∧ t' ∈ σ x' ∧ t ∈ σ y}

/-- **Forcing is monotone.** For every list of constraints `cs`, a larger assignment forces
more tokens: `σ ≤ σ'` implies `forced cs σ ≤ forced cs σ'`. -/
theorem monotone_forced {T : Type u} {V : Type v} (cs : List (Constraint T V)) :
    Monotone (forced cs) := by
  intro σ σ' h x t ht
  simp only [forced, Set.mem_union, Set.mem_ofPred_eq] at ht ⊢
  rcases ht with ht | ⟨t', x', y, hc, h₁, h₂⟩
  · exact Or.inl ht
  · exact Or.inr ⟨t', x', y, hc, h x' h₁, h y h₂⟩

/-- **One round of the constraints.** For a list of constraints `cs`, `consequence cs` is the
monotone map sending an assignment `σ` to the assignment `forced cs σ` of the tokens that `cs`
forces given `σ`. -/
def consequence {T : Type u} {V : Type v} (cs : List (Constraint T V)) :
    (V → Set T) →o (V → Set T) :=
  ⟨forced cs, monotone_forced cs⟩

/-- **Solutions are the prefixed points of one round.** For a list of constraints `cs`, an
assignment `σ` solves `cs` if and only if `consequence cs σ ≤ σ`. -/
theorem isSolution_iff_consequence_le {T : Type u} {V : Type v} {cs : List (Constraint T V)}
    {σ : V → Set T} : IsSolution cs σ ↔ consequence cs σ ≤ σ := by
  change IsSolution cs σ ↔ forced cs σ ≤ σ
  constructor
  · intro h x t ht
    simp only [forced, Set.mem_union, Set.mem_ofPred_eq] at ht
    rcases ht with hm | ⟨t', x', y, hc, h₁, h₂⟩
    · exact h _ hm
    · exact h _ hc h₁ h₂
  · intro h c hc
    cases c with
    | mem t x => exact h x (Or.inl hc)
    | cond t x y z => exact fun h₁ u hu => h z (Or.inr ⟨t, x, y, hc, h₁, hu⟩)

/-- **The least solution.** For a list of constraints `cs`, `leastSolution cs` is the least fixed
point of `consequence cs` in the complete lattice of assignments `V → Set T`. -/
def leastSolution {T : Type u} {V : Type v} (cs : List (Constraint T V)) : V → Set T :=
  (consequence cs).lfp

/-- **The least solution is a solution.** For every list of constraints `cs`, the assignment
`leastSolution cs` satisfies every constraint of `cs`. -/
theorem isSolution_leastSolution {T : Type u} {V : Type v} (cs : List (Constraint T V)) :
    IsSolution cs (leastSolution cs) := by
  exact isSolution_iff_consequence_le.2 (consequence cs).map_lfp.le

/-- **The least solution lies below every solution.** If the assignment `σ` solves the list of
constraints `cs`, then `leastSolution cs ≤ σ`: for every variable `x`,
`leastSolution cs x ⊆ σ x`. -/
theorem leastSolution_le {T : Type u} {V : Type v} {cs : List (Constraint T V)}
    {σ : V → Set T} (h : IsSolution cs σ) : leastSolution cs ≤ σ := by
  exact (consequence cs).lfp_le (isSolution_iff_consequence_le.1 h)

/-- **Constraint variables of closure analysis.** For a program over names `Var` with labels
`Lab`, a constraint variable is `var x`, shared by the binders and the occurrences of the name
`x`, or `node l`, the variable of the abstraction or application labelled `l`. The tokens of the
analysis are the labels of abstractions. -/
inductive Tok (Var : Type u) (Lab : Type v) : Type (max u v) where
  /-- The variable of the name `x`. -/
  | var (x : Var)
  /-- The variable of the node labelled `l`. -/
  | node (l : Lab)
  deriving DecidableEq

/-- **The constraint variable of a node.** `e.tok` is the constraint variable `[[e]]` of the node
`e`: `var x` for an occurrence `var x l` of the name `x`, and `node l` for an abstraction or an
application labelled `l`. -/
def Tm.tok {Var : Type u} {Lab : Type v} : Tm Var Lab → Tok Var Lab
  | .var x _ => .var x
  | .lam _ _ l => .node l
  | .app _ _ l => .node l

/-- **The closure-analysis constraints of a program.** For a program `P`, `constraints P` contains
`mem l (node l)` for every abstraction `lam x b l` of `P`, and, for every application
`app e₁ e₂ l` of `P` and every abstraction `lam x b l'` of `P`, the constraints
`cond l' e₁.tok e₂.tok (var x)` and `cond l' e₁.tok b.tok (node l)`: if the operator may evaluate
to the abstraction labelled `l'`, the argument flows into its parameter and the values of its
body are among the results of the application (Møller and Schwartzbach, *Static Program
Analysis*, §9.1). -/
def constraints {Var : Type u} {Lab : Type v} (P : Tm Var Lab) :
    List (Constraint Lab (Tok Var Lab)) :=
  P.subterms.flatMap fun e =>
    match e with
    | .var _ _ => []
    | .lam _ _ l => [.mem l (.node l)]
    | .app e₁ e₂ l =>
      (P.subterms.flatMap fun f =>
        match f with
        | .lam x b l' => [.cond l' e₁.tok e₂.tok (.var x), .cond l' e₁.tok b.tok (.node l)]
        | _ => [])

/-- **Membership in the constraints of a program.** A constraint `c` belongs to `constraints P`
if and only if `c = mem l (node l)` for some abstraction `lam x b l` of `P`, or `c` is one of
`cond l' e₁.tok e₂.tok (var x)` and `cond l' e₁.tok b.tok (node l)` for some application
`app e₁ e₂ l` and some abstraction `lam x b l'` of `P`. -/
theorem mem_constraints_iff {Var : Type u} {Lab : Type v} {P : Tm Var Lab}
    {c : Constraint Lab (Tok Var Lab)} :
    c ∈ constraints P ↔
      (∃ x b l, Tm.lam x b l ∈ P.subterms ∧ c = .mem l (.node l)) ∨
        ∃ e₁ e₂ l x b l', Tm.app e₁ e₂ l ∈ P.subterms ∧ Tm.lam x b l' ∈ P.subterms ∧
          (c = .cond l' e₁.tok e₂.tok (.var x) ∨ c = .cond l' e₁.tok b.tok (.node l)) := by
  simp only [constraints, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hc⟩
    cases e with
    | var y l => simp at hc
    | lam x b l => exact Or.inl ⟨x, b, l, he, by simpa using hc⟩
    | app e₁ e₂ l =>
      simp only [List.mem_flatMap] at hc
      obtain ⟨f, hf, hc⟩ := hc
      cases f with
      | var y l' => simp at hc
      | lam x b l' => exact Or.inr ⟨e₁, e₂, l, x, b, l', he, hf, by simpa using hc⟩
      | app f₁ f₂ l' => simp at hc
  · rintro (⟨x, b, l, he, rfl⟩ | ⟨e₁, e₂, l, x, b, l', he, hf, hc⟩)
    · exact ⟨_, he, by simp⟩
    · refine ⟨_, he, ?_⟩
      simp only [List.mem_flatMap]
      exact ⟨_, hf, by rcases hc with rfl | rfl <;> simp⟩

end Cslib.Languages.LambdaCalculus.ZeroCFA
