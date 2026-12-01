/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Logics.FirstOrder.Symbols
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Satisfiability
public import MathlibExt.ModelTheory.PrenexReduction

/-!
# Prefix-vocabulary classes

A class restricts the quantifier prefix, the number of distinct symbols actually used at each
arity, and the use of equality. Vocabulary counts reuse Atlas's first-order symbol sets.
The satisfiability problem is relative to one fixed coding of the closed syntax. No
classification of decidable and undecidable classes is asserted here.

## References

* Yu. Sh. Gurevich, *The decision problem for standard classes*,
  Journal of Symbolic Logic 41 (1976), 460–464, §§1–2.
* E. Börger, E. Grädel, and Y. Gurevich, *The Classical Decision Problem*,
  Springer, 1997, doi:10.1007/978-3-642-59207-2.
-/

@[expose] public section

namespace FirstOrder.Language

/-- One occurrence, or any finite number of occurrences, of a quantifier. -/
inductive PrefixBlock
  | one (q : PrenexQuantifier)
  | anyNumber (q : PrenexQuantifier)

/-- The prefix is a concatenation of the specified blocks. A repeated block can be empty. -/
def PrefixBlock.Matches : List PrefixBlock → List PrenexQuantifier → Prop
  | [], qs => qs = []
  | .one q :: bs, qs => ∃ tail, qs = q :: tail ∧ Matches bs tail
  | .anyNumber q :: bs, qs =>
      ∃ (n : ℕ) (tail : List PrenexQuantifier), qs = List.replicate n q ++ tail ∧ Matches bs tail

/-- The outer sequence of quantifiers, in order from the outside towards the matrix. -/
def PrenexFormula.outerPrefix {L : Language} {α : Type*} :
    ∀ {n}, PrenexFormula L α n → List PrenexQuantifier
  | _, .quant q φ => q :: φ.outerPrefix
  | _, _ => []

/-- The surface formula contains an equality atom. The logical equality sign is not an element
of `L.Symbols`, so it is checked separately from `Cslib.Logic.FOL.formulaSymbols`. -/
def PrenexFormula.UsesEquality {L : Language} {α : Type*} :
    ∀ {n}, PrenexFormula L α n → Prop
  | _, .equal _ _ => True
  | _, .bot | _, .rel _ _ => False
  | _, .neg φ | _, .quant _ φ => φ.UsesEquality
  | _, .conj φ ψ | _, .disj φ ψ | _, .imp φ ψ | _, .iff φ ψ => φ.UsesEquality ∨ ψ.UsesEquality

/-- The constraints defining a prefix-vocabulary class. `none` allows every prefix, `⊤` places
no bound at the given arity, and `0` excludes symbols of that arity. The usual positive-arity
lists specify entries at `1, 2, …`; set the entry at `0` to `0` if nullary symbols are excluded. -/
structure PrefixVocabularyClass where
  prefixBlocks : Option (List PrefixBlock)
  relationBound : ℕ → ℕ∞
  functionBound : ℕ → ℕ∞
  allowsEquality : Bool

/-- The quantifier prefix is allowed by the class's block pattern. -/
def PrefixVocabularyClass.AllowsPrefix (C : PrefixVocabularyClass) (qs : List PrenexQuantifier) :
    Prop :=
  match C.prefixBlocks with
  | none => True
  | some bs => PrefixBlock.Matches bs qs

/-- A member is a closed prenex formula with an allowed prefix and vocabulary. The bounds count
distinct symbols used by the formula, not all symbols available in the ambient language. -/
def PrefixVocabularyClass.Contains (C : PrefixVocabularyClass) {L : Language}
    (φ : PrenexFormula L Empty 0) : Prop :=
  let S := Cslib.Logic.FOL.formulaSymbols φ.toBoundedFormula
  φ.IsPrenex ∧ C.AllowsPrefix φ.outerPrefix ∧
    (φ.UsesEquality → C.allowsEquality = true) ∧
    (∀ n, {r : Σ k, L.Relations k | Sum.inr r ∈ S ∧ r.1 = n}.encard ≤ C.relationBound n) ∧
    (∀ n, {f : Σ k, L.Functions k | Sum.inl f ∈ S ∧ f.1 = n}.encard ≤ C.functionBound n)

/-- Relative to a fixed primitive-recursive coding of the closed syntax, satisfiability in a
class is decidable if a multi-stack machine gives the correct answer on every member.
Its answers outside the class are unrestricted. Comparing classes uses the same coding. -/
def PrefixVocabularyClass.HasDecidableSatisfiability (C : PrefixVocabularyClass) (L : Language)
    [Primcodable (PrenexFormula L Empty 0)] : Prop :=
  ∃ accepts : PrenexFormula L Empty 0 → Prop,
    Cslib.Decidability.TM2Decidable accepts ∧
    ∀ φ, C.Contains φ → (accepts φ ↔ ({φ.toBoundedFormula} : L.Theory).IsSatisfiable)

end FirstOrder.Language
