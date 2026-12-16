/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.PrefixVocabulary

public section

namespace FirstOrder.Language

/-- Apply a quantifier word, in outermost-to-innermost order, to a matrix. -/
@[expose] def PrenexFormula.quantifyPrefix {L : Language} {α : Type*} :
    (qs : List PrenexQuantifier) → {n : ℕ} →
      PrenexFormula L α (qs.length + n) → PrenexFormula L α n
  | [], _, φ => by simpa only [List.length_nil, Nat.zero_add] using φ
  | q :: qs, n, φ =>
      .quant q (quantifyPrefix qs (n := n + 1)
        (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using φ))

/-- **Prefix decomposition and coded satisfiability.**
A sentence belongs to a class precisely when it is an allowed finite quantifier prefix applied to a
quantifier-free matrix, whose distinct relation and function symbols satisfy the bounds at every
arity and whose equality atoms are permitted. Over `prefixVocabularyLanguage`, with natural-numbered
relation and function symbols at each arity, satisfiability in the class is decidable exactly when a
multi-stack machine decides a predicate on natural numbers that accepts each class member's
structural code exactly when that sentence is satisfiable. No correctness condition is imposed on
other inputs. Starred blocks may be empty, an unrestricted prefix accepts every word, and an
infinite vocabulary bound imposes no restriction. Arity zero is specified separately from the
conventional lists indexed by positive arities.

Sources: Börger, Grädel and Gurevich, *The Classical Decision Problem*, Springer, 1997,
pp. 6–8, Definition 1.3.1, doi:10.1007/978-3-642-59207-2; Grädel, *Decidable fragments of
first-order and fixed-point logic*, slide “Prefix-vocabulary classes”. -/
public theorem_wanted prefixVocabularyClass_characterization (C : PrefixVocabularyClass) :
    (∀ (L : Language) (φ : PrenexFormula L Empty 0),
      C.Contains φ ↔
        ∃ (qs : List PrenexQuantifier) (matrix : PrenexFormula L Empty qs.length),
          φ = matrix.quantifyPrefix qs (n := 0) ∧
          matrix.IsQuantifierFree ∧
          C.AllowsPrefix qs ∧
          (matrix.UsesEquality → C.allowsEquality = true) ∧
          (∀ n, {r : Σ k, L.Relations k |
            Sum.inr r ∈ Cslib.Logic.FOL.formulaSymbols matrix.toBoundedFormula ∧ r.1 = n}.encard
              ≤ C.relationBound n) ∧
          (∀ n, {f : Σ k, L.Functions k |
            Sum.inl f ∈ Cslib.Logic.FOL.formulaSymbols matrix.toBoundedFormula ∧ f.1 = n}.encard
              ≤ C.functionBound n)) ∧
    (C.HasDecidableSatisfiability ↔
      ∃ accepts : ℕ → Prop,
        Cslib.Decidability.TM2Decidable accepts ∧
        ∀ (qs : List PrenexQuantifier)
          (matrix : PrenexFormula prefixVocabularyLanguage Empty qs.length),
          matrix.IsQuantifierFree → C.Contains (matrix.quantifyPrefix qs (n := 0)) →
            (accepts (matrix.quantifyPrefix qs (n := 0)).prefixVocabularyCode ↔
              ({(matrix.quantifyPrefix qs (n := 0)).toBoundedFormula} :
                prefixVocabularyLanguage.Theory).IsSatisfiable))

end FirstOrder.Language
