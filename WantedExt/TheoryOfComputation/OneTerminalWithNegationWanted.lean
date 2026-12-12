/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.AutomatedReasoning.WordEquationsWithLength.LengthRegularConstraints
public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.WordEquationsWithLength.OneTerminalWithNegationWanted

open Cslib.AutomatedReasoning.StringConstraints

def extendLengthExpr (n m : Nat) (e : LinearExpr n) : LinearExpr (n + m) :=
  ⟨e.constant, e.terms.map fun (i, c) => (Fin.castAdd m i, c)⟩

abbrev LengthInput (k : Nat) :=
  Σ n : Nat, WordEq (Fin (k + 1)) (Fin n) × List (LinearExpr n)

abbrev OneTerminalOutput (k n : Nat) :=
  Σ m : Nat, List (WordEq (Fin (k + 1)) (Fin (n + m))) ×
    List (WordEq (Fin (k + 1)) (Fin (n + m))) × List (LinearExpr (n + m))

def encodeInput (k : Nat) (p : LengthInput k) : List Bool :=
  (⟨p.2.1, some (LengthConstraint.system p.2.2), []⟩ :
    ConstrainedWordEquation k p.1).encode

def encodeOutput (k : Nat) (p : Σ n : Nat, OneTerminalOutput k n) : List Bool :=
  let encodeEquation := fun q : WordEq (Fin (k + 1)) (Fin (p.1 + p.2.1)) =>
    Binary.fields Binary.encodeSymbol q.lhs ++ Binary.fields Binary.encodeSymbol q.rhs
  Cslib.CookLevin.encodeNatPrefix p.1 ++ Cslib.CookLevin.encodeNatPrefix p.2.1 ++
    Binary.fields encodeEquation p.2.2.1 ++ Binary.fields encodeEquation p.2.2.2.1 ++
    Binary.encodeLength (some (LengthConstraint.system p.2.2.2.2))

/-- **Negation reduces length constraints to one-terminal equations.** Over the finite
alphabet `Fin (k + 1)` with at least two letters, fix a letter `a`. There is a uniform
Turing-computable transformation taking every word equation in `n` variables and finite
system `θ` of signed affine length equalities to an equisatisfiable finite conjunction
of equations and disequations using only `a` as a literal constant. The variable context
extends to `Fin (n + m)` via `Fin.castAdd m`, and the new finite length system contains
every original equality with its indices transported by this inclusion. Substitutions
still take values in words over the entire alphabet, and may assign empty words.

Inputs use `ConstrainedWordEquation.encode`. Outputs encode `n`, the number `m` of fresh
variables, the equation list, the disequation list, and the length system, using the same
self-delimiting binary natural-number and signed-affine encodings. Computability is by a
finite multi-stack Turing machine; no time bound is asserted.

Sources: Day, Ganesh, He, Manea and Nowotka, *The Satisfiability of Word Equations:
Decidable and Undecidable Theories*, RP 2018, Theorem 3 and its preceding paragraph,
https://doi.org/10.1007/978-3-030-00250-3_2; their extended version, *The Satisfiability
of Extended Word Equations: The Boundary Between Decidability and Undecidability*,
Theorem 5.2, https://arxiv.org/abs/1802.00523v1; Day, Ganesh, Grewal, Konefal and
Manea, *A Closer Look at the Expressive Power of Logics Based on Word Equations*,
Theory of Computing Systems 68 (2024), Lemma 3,
https://doi.org/10.1007/s00224-023-10154-8. -/
public theorem_wanted negation_reduces_length_constraints_to_one_terminal
    (k : Nat) (hA : 2 ≤ k + 1) (a : Fin (k + 1)) :
    ∃ reduce : (n : Nat) → WordEq (Fin (k + 1)) (Fin n) →
      List (LinearExpr n) → OneTerminalOutput k n,
      Nonempty (Turing.TM2Computable (encodeInput k) (encodeOutput k)
        (fun p : LengthInput k => ⟨p.1, reduce p.1 p.2.1 p.2.2⟩)) ∧
      ∀ (n : Nat) (e : WordEq (Fin (k + 1)) (Fin n)) (θ : List (LinearExpr n)),
        let result := reduce n e θ
        let m := result.1
        let equations := result.2.1
        let disequations := result.2.2.1
        let θ' := result.2.2.2
        (∀ q ∈ equations ++ disequations, ∀ b : Fin (k + 1),
          Sum.inl b ∈ q.lhs ++ q.rhs → b = a) ∧
        (∀ c ∈ θ, extendLengthExpr n m c ∈ θ') ∧
        ((∃ σ : Fin (n + m) → List (Fin (k + 1)),
          (∀ q ∈ equations, q.Satisfies σ) ∧
          (∀ q ∈ disequations, ¬ q.Satisfies σ) ∧
          (LengthConstraint.system θ').Realize (fun i => (σ i).length)) ↔
          (⟨e, some (LengthConstraint.system θ), []⟩ :
            ConstrainedWordEquation k n).Satisfiable)

end Cslib.AutomatedReasoning.WordEquationsWithLength.OneTerminalWithNegationWanted
