/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.Pebbling

public section

namespace Cslib.Logic.LegacyPL.Pebbling

/-- Pebbling formulas and their canonical Boolean substitutions, as in Nordström,
*Pebble games, proof complexity, and time-space trade-offs*, LMCS 9(3:15) (2013),
Definitions 2.11 and 2.12, https://arxiv.org/abs/1307.3913; and Ben-Sasson,
Impagliazzo and Wigderson, *Near optimal separation of tree-like and general resolution*,
Combinatorica 24 (2004), 585–603.

`Dag n` represents a finite acyclic graph with a unique sink and in-degree at most two;
its sink supplies nonemptiness. The vertex clause at a source is a positive unit clause.
The pebbling formula is minimally unsatisfiable, has exactly `n + 1` distinct clauses
over exactly `n` variables, and has width at most three. For every nonconstant Boolean
`Block ℓ`, canonical maxterms on disjoint blocks are distributed through each clause.
Substitution preserves the intended semantics, remains unsatisfiable, and has strictly
fewer than `(n + 1) * 2 ^ (3 * ℓ)` clauses, each of width at most `3 * ℓ`.
Clauses and formulas use the existing finite-set representation, so counts ignore
multiplicity. -/
public theorem_wanted pebblingFormula_spec {n : ℕ} (G : Dag n) :
    G.formula = insert {(G.sink.val, false)}
      ((Finset.univ : Finset (Fin n)).image fun v =>
        insert (v.val, true) ((G.pred v).image fun u => (u.val, false))) ∧
    (∀ σ : ℕ → Bool, ¬ Satisfies σ G.formula) ∧
    (∀ C ∈ G.formula, ∃ σ : ℕ → Bool, Satisfies σ (G.formula.erase C)) ∧
    G.formula.card = n + 1 ∧
    (∀ x : ℕ, (∃ C ∈ G.formula, ∃ b : Bool, (x, b) ∈ C) ↔ x < n) ∧
    (∀ C ∈ G.formula, C.card ≤ 3) ∧
    (∀ (ℓ : ℕ) (f : Block ℓ),
      Function.Injective (fun p : Fin n × Fin ℓ => Nat.pair p.1.val p.2.val) ∧
      (∀ l : Lit, f.literal l =
        (Finset.univ.filter fun a : Fin ℓ → Bool => f.eval a ≠ l.2).image
          (Block.maxterm l.1)) ∧
      (∀ C : Finset Lit, f.clause C =
        (Fintype.piFinset fun l : C => f.literal l.val).image
          (fun cs => Finset.univ.biUnion fun l : C => cs l)) ∧
      f.substitute G.formula = G.formula.biUnion f.clause ∧
      (∀ (σ : ℕ → Bool) (l : Lit),
        Satisfies σ (f.literal l) ↔ f.eval (Block.read σ l.1) = l.2) ∧
      (∀ σ : ℕ → Bool, Satisfies σ (f.substitute G.formula) ↔
        Satisfies (fun x => f.eval (Block.read σ x)) G.formula) ∧
      (∀ σ : ℕ → Bool, ¬ Satisfies σ (f.substitute G.formula)) ∧
      (f.substitute G.formula).card < (n + 1) * 2 ^ (3 * ℓ) ∧
      (∀ D ∈ f.substitute G.formula, D.card ≤ 3 * ℓ))

end Cslib.Logic.LegacyPL.Pebbling
