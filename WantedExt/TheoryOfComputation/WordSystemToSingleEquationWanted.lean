/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations
public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

namespace Cslib.WordSystemToSingleEquationWanted

open Cslib.AutomatedReasoning.StringConstraints

/-- The separator construction for a finite system of word equations. -/
def singleEquation {A V : Type*} (a b : A) (es : List (WordEq A V)) : WordEq A V where
  lhs := es.flatMap (fun e => e.lhs ++ [Sum.inl a]) ++
    es.flatMap WordEq.rhs ++ es.flatMap (fun e => e.lhs ++ [Sum.inl b])
  rhs := es.flatMap (fun e => e.rhs ++ [Sum.inl a]) ++
    es.flatMap WordEq.lhs ++ es.flatMap (fun e => e.rhs ++ [Sum.inl b])

/-- Constants are single tokens; variable names are delimited binary natural numbers.
Tags 0 and 3 delimit a variable, while tags 1 and 2 represent its bits. -/
def encodeSymbol {A : Type} : A ⊕ ℕ → List (Fin 6 ⊕ A)
  | Sum.inl a => [Sum.inr a]
  | Sum.inr n => [Sum.inl 0] ++
    (Computability.encodeNat n).map (fun bit => Sum.inl (if bit then 2 else 1)) ++
      [Sum.inl 3]

/-- Tag 4 separates the sides and tag 5 terminates the equation. -/
def encodeEquation {A : Type} (e : WordEq A ℕ) : List (Fin 6 ⊕ A) :=
  e.lhs.flatMap encodeSymbol ++ [Sum.inl 4] ++
    e.rhs.flatMap encodeSymbol ++ [Sum.inl 5]

/-- A system is encoded by concatenating its delimited equations. -/
def encodeSystem {A : Type} (es : List (WordEq A ℕ)) : List (Fin 6 ⊕ A) :=
  es.flatMap encodeEquation

/-- Over a finite alphabet with distinct letters `a` and `b`, every finite system
has exactly the same solutions as `singleEquation a b es`, including substitutions
with empty images. Its sides are respectively
`L₁ a ⋯ Lₖ a R₁ ⋯ Rₖ L₁ b ⋯ Lₖ b` and
`R₁ a ⋯ Rₖ a L₁ ⋯ Lₖ R₁ b ⋯ Rₖ b`; the empty system gives `ε = ε`.

The construction is polynomial-time computable by a finite multi-stack Turing
machine under `encodeSystem` and `encodeEquation`. For this computational clause,
variables have binary natural-number names; every finite system over an arbitrary
variable set can be represented by naming its finitely many occurring variables.
Alphabet letters are tokens in the fixed finite alphabet `Fin 6 ⊕ A`.

Sources: V. Diekert, "Makanin's Algorithm for Solving Word Equations with Regular
Constraints", Report 1998/02, Universität Stuttgart (1998), Proposition 2.9,
Section 2.4; M. Lothaire, *Algebraic Combinatorics on Words* (2002), Chapter 12,
https://doi.org/10.1017/CBO9781107326019.013; A. Saarela, "Hardness Results for
Constant-Free Pattern Languages and Word Equations", ICALP 2020, Section 2,
https://doi.org/10.4230/LIPIcs.ICALP.2020.140. -/
public theorem_wanted word_system_to_single_equation_wanted :
    ∀ {A : Type} [Fintype A] (a b : A) (hab : a ≠ b),
      (∀ {V : Type} (es : List (WordEq A V)) (σ : V → List A),
        (∀ e ∈ es, e.Satisfies σ) ↔ (singleEquation a b es).Satisfies σ) ∧
      (∀ {V : Type}, singleEquation a b ([] : List (WordEq A V)) = ⟨[], []⟩) ∧
      Nonempty (Turing.TM2ComputableInPolyTime
        (encodeSystem (A := A)) (encodeEquation (A := A))
        (singleEquation (V := ℕ) a b))

end Cslib.WordSystemToSingleEquationWanted
