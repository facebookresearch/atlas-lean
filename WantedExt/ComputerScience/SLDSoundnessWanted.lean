/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import WantedExt.ComputerScience.SLDResolutionWanted
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax

/-!
# Soundness of SLD resolution

Every atom of the computed instance of an SLD refutation is a logical consequence of the
program, and every ground atom with an SLD refutation lies in the least Herbrand model.
-/

@[expose] public section

namespace Cslib.LogicProgramming.SLD

universe u v w

def atomFormula {L : FirstOrder.Language.{u, v}} (a : Atom L) : L.Formula ℕ :=
  a.predicate.formula a.args

def clauseFormula {L : FirstOrder.Language.{u, v}} (c : Clause L) : L.Formula ℕ :=
  (c.2.map atomFormula).foldr FirstOrder.Language.BoundedFormula.imp (atomFormula c.1)

def groundInstances {L : FirstOrder.Language.{u, v}} (P : Set (Clause L)) :
    Set (DefiniteClause (Atom L)) :=
  {c | ∃ cl ∈ P, ∃ σ : Substitution L, (∀ x, (σ x).varFinset = ∅) ∧
    c.head = cl.1.subst σ ∧ c.body = cl.2.map fun a ↦ a.subst σ}

/-- **Soundness of SLD resolution.** If a definite program `P` has an SLD refutation of the goal
`← Q₀` with computed instance `Q₀θ`, then every atom of `Q₀θ` is a logical consequence of `P`:
each atom holds, under every assignment of its variables, in every model of `P` with nonempty
domain. In particular, over a signature with at least one constant symbol, every ground atom with
an SLD refutation lies in the least Herbrand model `M_P`.

Sources: H. Strass (based on slides by M. Thielscher), *Correctness of SLD Resolution*, Lecture 4
of Foundations of Logic Programming, TU Dresden, 2026, Theorem 4.4,
`https://iccl.inf.tu-dresden.de/w/images/3/33/FLP2026-04.pdf`;
H. Strass (based on slides by M. Thielscher), *Least Herbrand Models*, Lecture 5 of Foundations
of Logic Programming, TU Dresden, 2026, Theorems 4.29 and 4.37,
`https://iccl.inf.tu-dresden.de/w/images/8/8b/FLP2026-05.pdf`;
J. W. Lloyd, *Foundations of Logic Programming*, 2nd ed., Springer, 1987;
K. R. Apt, *From Logic Programming to Prolog*, Prentice Hall, 1997. -/
theorem_wanted sld_soundness (L : FirstOrder.Language.{u, v}) (P : Set (Clause L)) :
    (∀ (Q₀ : Query L) (d : List (Step L)), Successful P Q₀ d →
      ∀ (M : Type w) [L.Structure M] [Nonempty M],
        (∀ c ∈ P, ∀ v : ℕ → M, (clauseFormula c).Realize v) →
        ∀ A ∈ computedInstance Q₀ d, ∀ v : ℕ → M, (atomFormula A).Realize v)
    ∧ ∀ [Nonempty L.Constants] (A : Atom L), A.vars = ∅ →
      (∃ d : List (Step L), Successful P [A] d) → A ∈ leastModel (groundInstances P)

end Cslib.LogicProgramming.SLD
