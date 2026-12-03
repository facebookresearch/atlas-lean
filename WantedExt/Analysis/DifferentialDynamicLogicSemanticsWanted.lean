/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.DL.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Interval.Set.Basic

/-!
# Hybrid programs and differential dynamic logic semantics

The transition semantics of hybrid programs and the satisfaction clauses of
differential dynamic logic, stated as a `def_wanted` against the proved
`Cslib.DL` grammar: a bundled evolution relation whose specification pins
every semantic clause of the page, with the continuous part characterized
by `IsEvolutionFlow`.
-/

@[expose] public section

namespace MathlibExt.Analysis.DifferentialDynamicLogicSemanticsWanted

open Cslib.DL

universe u

/-- **Evolution flow.** A flow of the ODE system `sys` from `s` to `t` over duration `r`
with evolution domain `Q`: `r ≥ 0`; `φ 0 = s` and `φ r = t`; every `φ tm` with
`tm ∈ [0, r]` lies in `Q`; each variable outside `sys` keeps its initial value along `φ`;
and for every equation `x' = e` in `sys`, `φ · x` has derivative `e.eval (φ t₀)` at every
`t₀ ∈ [0, r]`. Here `Q` is the denotation of the evolution-domain formula, `φ` is total
but constrained only on `[0, r]`, and a variable named twice must satisfy both
equations (cf. the raw `Cslib.DL.Program.ode` syntax). -/
public def IsEvolutionFlow {V : Type u} (sys : List (V × Term V))
    (Q : Set (State V)) (s t : State V) (r : ℝ) (φ : ℝ → State V) : Prop :=
  0 ≤ r ∧
  φ 0 = s ∧
  φ r = t ∧
  (∀ tm ∈ Set.Icc 0 r, φ tm ∈ Q) ∧
  (∀ y, y ∉ sys.unzip.1 → ∀ tm ∈ Set.Icc 0 r, φ tm y = s y) ∧
  ∀ x e, (x, e) ∈ sys → ∀ t₀ ∈ Set.Icc 0 r,
    HasDerivAt (fun tm => φ tm x) (e.eval (φ t₀)) t₀

/-- **Differential dynamic logic semantics.** The transition semantics of hybrid
programs and the satisfaction relation of differential dynamic logic, for
variables `V` with decidable equality: one `Evolution V` whose specification
conjoins every semantic clause of the page. Its evolution clause holds exactly
for the ODE flows characterized by `IsEvolutionFlow`; the `.ode` program clause
states the same flows with the evolution-domain formula read through
satisfaction (`Sat`); assignment, nondeterministic assignment, test, sequential
composition, choice and iteration are the single-variable update, arbitrary
update, self-loop-on-truth, relational composition, union and
reflexive-transitive-closure clauses; and the box and diamond clauses quantify
over successors universally and existentially. States (a real per variable),
the program and formula grammars and term evaluation are the proved `Cslib.DL`
declarations, reused here; the `DecidableEq V` binder is inherited from the
`Cslib.DL.ProgRel` and `Cslib.DL.Sat` signatures.

Sources: A. Platzer, Overview of Logical Foundations of Cyber-Physical Systems,
Carnegie Mellon University (arXiv:1910.11232, https://arxiv.org/pdf/1910.11232),
Definition 1 (hybrid programs), Definition 2 (transition semantics) and
Definition 4 (semantics of formulas), for all constructs except `x := *`, which
these definitions do not include; its clause is defined on the page directly.
A. Platzer, Differential Dynamic Logic for Hybrid Systems, Journal of Automated
Reasoning 41(2) (2008) 143–189 (https://symbolaris.com/pub/freedL.pdf),
Definition 5 (transition semantics of hybrid programs, with flows of duration
`r ≥ 0` respecting the evolution domain). -/
public def_wanted differential_dynamic_logic_semantics {V : Type u} [DecidableEq V] :
    { ev : Evolution V //
      (∀ (sys : List (V × Term V)) (Q : Set (State V)) (s t : State V),
        ev sys Q s t ↔
          ∃ r : ℝ, ∃ φ : ℝ → State V, IsEvolutionFlow sys Q s t r φ) ∧
      (∀ (sys : List (V × Term V)) (Q : Formula V) (s t : State V),
        ProgRel ev (.ode sys Q) s t ↔
          ∃ r : ℝ, ∃ φ : ℝ → State V,
            IsEvolutionFlow sys {u | Sat ev Q u} s t r φ) ∧
      (∀ (x : V) (e : Term V) (s t : State V),
        ProgRel ev (.assign x e) s t ↔ t = Function.update s x (e.eval s)) ∧
      (∀ (x : V) (s t : State V),
        ProgRel ev (.assignAny x) s t ↔
          ∃ v : ℝ, t = Function.update s x v) ∧
      (∀ (Q : Formula V) (s t : State V),
        ProgRel ev (.test Q) s t ↔ (t = s ∧ Sat ev Q s)) ∧
      (∀ (α β : Program V) (s t : State V),
        ProgRel ev (.seq α β) s t ↔
          ∃ u, ProgRel ev α s u ∧ ProgRel ev β u t) ∧
      (∀ (α β : Program V) (s t : State V),
        ProgRel ev (.choice α β) s t ↔
          ProgRel ev α s t ∨ ProgRel ev β s t) ∧
      (∀ (α : Program V) (s t : State V),
        ProgRel ev (.loop α) s t ↔
          Relation.ReflTransGen (ProgRel ev α) s t) ∧
      (∀ (α : Program V) (P : Formula V) (s : State V),
        Sat ev (.box α P) s ↔ ∀ t, ProgRel ev α s t → Sat ev P t) ∧
      (∀ (α : Program V) (P : Formula V) (s : State V),
        Sat ev (.dia α P) s ↔ ∃ t, ProgRel ev α s t ∧ Sat ev P t) }

end MathlibExt.Analysis.DifferentialDynamicLogicSemanticsWanted
