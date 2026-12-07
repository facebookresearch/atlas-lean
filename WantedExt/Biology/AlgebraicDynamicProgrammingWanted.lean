/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.Pi
public import Mathlib.Data.W.Basic

/-! # Algebraic dynamic programming and Bellman's principle -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.AlgebraicDynamicProgrammingWanted

/-- Ordered Cartesian combinations, retaining multiplicities and including the empty tuple. -/
def combinations {V : Type*} (k : ℕ) (z : Fin k → List V) : List (Fin k → V) :=
  (List.pi (List.finRange k) z).map fun x i => x i (List.mem_finRange i)

/-- Apply a signature operation to every combination of its argument answers. -/
def applyAnswers {V : Type*} (k : ℕ) (f : (Fin k → V) → V)
    (z : Fin k → List V) : List V :=
  (combinations k z).map f

/-- A signature evaluation algebra with its list-valued objective. -/
structure EvaluationAlgebra (S V : Type*) (arity : S → ℕ) where
  operation : (f : S) → (Fin (arity f) → V) → V
  objective : List V → List V

/-- Interpretation of a signature tree by its evaluation algebra. -/
def EvaluationAlgebra.evaluate {S V : Type*} {arity : S → ℕ}
    (E : EvaluationAlgebra S V arity) : WType (fun f => Fin (arity f)) → V :=
  WType.elim V fun p => E.operation p.1 p.2

/-- Bellman's principle, for every arity and all lists, including empty lists. -/
structure Bellman {S V : Type*} {arity : S → ℕ}
    (E : EvaluationAlgebra S V arity) : Prop where
  operation : ∀ (f : S) (z : Fin (arity f) → List V),
    E.objective (applyAnswers (arity f) (E.operation f) z) =
      E.objective (applyAnswers (arity f) (E.operation f) (fun i => E.objective (z i)))
  alternatives : ∀ z z' : List V,
    E.objective (z ++ z') = E.objective (E.objective z ++ E.objective z')

/-- An ADP problem with finite, ordered search spaces of derivation trees.
Distinct derivation trees may describe the same secondary structure. -/
structure ADPProblem (A S V : Type*) (arity : S → ℕ) where
  grammar : WType (fun f => Fin (arity f)) → Prop
  yield : WType (fun f => Fin (arity f)) → List A
  algebra : EvaluationAlgebra S V arity
  candidates : List A → List (WType (fun f => Fin (arity f)))
  candidates_nodup : ∀ w, (candidates w).Nodup
  mem_candidates : ∀ w t, t ∈ candidates w ↔ grammar t ∧ yield t = w

/-- The answer is the objective applied to all evaluations of trees with the given yield. -/
def ADPProblem.answer {A S V : Type*} {arity : S → ℕ}
    (P : ADPProblem A S V arity) (w : List A) : List V :=
  P.algebra.objective ((P.candidates w).map P.algebra.evaluate)

/-- A finite expansion of a yield parser: alternatives and signature applications. -/
inductive ParseForest (S : Type*) (arity : S → ℕ) where
  | empty
  | choice (left right : ParseForest S arity)
  | node (f : S) (children : Fin (arity f) → ParseForest S arity)

/-- All derivation trees represented by a parser expansion, in parser order. -/
def ParseForest.trees {S : Type*} {arity : S → ℕ} :
    ParseForest S arity → List (WType (fun f => Fin (arity f)))
  | .empty => []
  | .choice left right => left.trees ++ right.trees
  | .node f children =>
      (combinations (arity f) (fun i => (children i).trees)).map (WType.mk f)

/-- Bottom-up evaluation with the objective applied at every intermediate answer list.
A memoized implementation may share equal subproblems of this expansion. -/
def ParseForest.pruned {S V : Type*} {arity : S → ℕ}
    (E : EvaluationAlgebra S V arity) : ParseForest S arity → List V
  | .empty => E.objective []
  | .choice left right => E.objective (left.pruned E ++ right.pruned E)
  | .node f children =>
      E.objective (applyAnswers (arity f) (E.operation f) (fun i => (children i).pruned E))

/-- If a yield parser represents exactly the finite grammar search space and its evaluation
algebra satisfies both equations of Bellman's principle, applying the objective to every
intermediate list of alternatives preserves `h [ε(t) | t ∈ G(w)]` for every input word.

The signature is `S` with `arity`; inputs are words over `A`; grammar trees are `WType`
trees; `mem_candidates` imposes grammar membership and yield equality. List order and
multiplicity are retained, and arity zero is included. Finiteness is expressed by complete
candidate lists and finite parser expansions. `candidates_nodup` excludes repeated trees,
but does not exclude different trees representing the same structure.

Polynomial efficiency is the source's informal "in general" remark and is not formalized here.
Bellman's equations alone do not bound grammar expansion, algebra-operation costs or output size.

Source: P. Steffen and R. Giegerich, "Versatile and declarative dynamic programming using
pair algebras", BMC Bioinformatics 6 (2005), 224, Definitions 1–3 and Theorem 1,
https://doi.org/10.1186/1471-2105-6-224. -/
public theorem_wanted pruned_eq_answer {A S V : Type*} (arity : S → ℕ)
    (P : ADPProblem A S V arity) (parser : List A → ParseForest S arity)
    (hparser : ∀ w, (parser w).trees = P.candidates w)
    (hBellman : Bellman P.algebra) :
    ∀ w, (parser w).pruned P.algebra = P.answer w

end WantedExt.Biology.AlgebraicDynamicProgrammingWanted
