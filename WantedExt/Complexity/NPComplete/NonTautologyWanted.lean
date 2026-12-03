/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# NON-TAUTOLOGY is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO8] NON-TAUTOLOGY;
S. A. Cook, "The complexity of theorem-proving procedures", Proceedings of the
3rd Annual ACM Symposium on Theory of Computing (STOC 1971), 151-158,
doi:10.1145/800157.805047.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Logics.Propositional.Legacy.Defs
public import CSLibExt.Logics.Propositional.NaturalDeduction.Semantics

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NonTautology

open Cslib.Logic.LegacyPL

/-!
# NON-TAUTOLOGY is NP-complete

INSTANCE: a Boolean expression `E` over a set `U` of variables, using the connectives `¬`
(not), `∨` (or), `∧` (and), and `→` (implies). QUESTION: is `E` not a tautology, i.e., is
there a truth assignment for `U` that makes `E` false?

The expression is a proposition of CSLib v4.35, restored as `Cslib.Logic.LegacyPL.Proposition`, over
the atoms `WithBot ℕ`: the atom `(x : ℕ)` is the variable `uₓ`, and negation is that logic's
`Proposition.neg A = A → ⊥`, where `⊥` is the atom `⊥`. Truth values are CSLibExt's
`Proposition.evalBool`, under the valuation that sends `⊥` to `false` and `uₓ` to `σ x`; with `⊥`
false, `¬A` evaluates to `!A` (`Proposition.evalBool_neg`).

Encoding: `U = {u₀, …, u_{n-1}}`, and `E` is written in postfix (reverse Polish) notation as a
list of tokens `(code, x)`: `(0, x)` is the variable `uₓ`, `(1, _)` is `¬`, and `(2, _)`,
`(3, _)`, `(4, _)` are `∧`, `∨`, `→`, applied to the two most recent subexpressions in their
written order. `parse` reads the tokens with a stack; a token list is an expression exactly when
the stack never underflows, every code is at most `4`, and one expression remains at the end.
Every expression has exactly one postfix spelling up to the ignored second component of operator
tokens. The instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- An instance: the number `n` of variables `u₀, …, u_{n-1}`, and the postfix token list of
the expression. -/
abbrev NonTautologyInstance := ℕ × List (ℕ × ℕ)

/-- One step of the postfix reader: push a variable, or replace the top one or two
subexpressions by their negation, conjunction, disjunction, or implication. The token `(0, x)`
pushes the variable `uₓ`; `(1, _)` replaces the top subexpression `a` by its negation
`Proposition.neg a`; `(2, _)`, `(3, _)` and `(4, _)` replace the top two, `b` above `a`, by
`a ∧ b`, `a ∨ b` and `a → b`, the operands in their written order. `none` records a stack
underflow or an unknown token code, and stays `none`. -/
def pushToken :
    Option (List (Proposition (WithBot ℕ))) → ℕ × ℕ → Option (List (Proposition (WithBot ℕ)))
  | some s, (0, x) => some (Proposition.atom (x : WithBot ℕ) :: s)
  | some (a :: s), (1, _) => some (Proposition.neg a :: s)
  | some (b :: a :: s), (2, _) => some (Proposition.and a b :: s)
  | some (b :: a :: s), (3, _) => some (Proposition.or a b :: s)
  | some (b :: a :: s), (4, _) => some (Proposition.imp a b :: s)
  | _, _ => none

/-- The expression spelled by a postfix token list, if the list spells exactly one. -/
def parse (toks : List (ℕ × ℕ)) : Option (Proposition (WithBot ℕ)) :=
  match toks.foldl pushToken (some []) with
  | some [A] => some A
  | _ => none

/-- The valuation of the atoms for a truth assignment `σ`: `⊥` is false and `uₓ` is `σ x`. -/
def valuation (σ : ℕ → Bool) : WithBot ℕ → Bool :=
  WithBot.recBotCoe false σ

/-- Well-formedness of an instance: the token list spells an expression, and every variable
token names one of `u₀, …, u_{n-1}`. -/
def WellFormed (i : NonTautologyInstance) : Prop :=
  (parse i.2).isSome ∧ ∀ t ∈ i.2, t.1 = 0 → t.2 < i.1

/-- Some truth assignment makes the expression false. Assignments are functions `ℕ → Bool`;
under `WellFormed` only their values on `0, …, n - 1` matter. -/
def NonTautologyFeasible (i : NonTautologyInstance) : Prop :=
  ∃ E, parse i.2 = some E ∧ ∃ σ : ℕ → Bool, E.evalBool (valuation σ) = false

open Classical in
/-- NON-TAUTOLOGY as a decision problem over bitstrings. -/
noncomputable def nonTautologyDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := NonTautologyInstance) x with
  | some i => decide (WellFormed i ∧ NonTautologyFeasible i)
  | none => false

/-- **NON-TAUTOLOGY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted nonTautology_mem_NP :
    nonTautologyDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to NON-TAUTOLOGY.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [LO8]; Cook (1971). -/
public theorem_wanted satDec_polyManyOneRed_nonTautology :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nonTautologyDec

end MetaMathlibExt.Complexity.NPComplete.NonTautology
