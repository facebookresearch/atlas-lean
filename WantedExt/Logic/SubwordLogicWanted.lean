/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.ModelTheory.SubwordLogic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.Data.List.OfFn

public section

namespace FirstOrder.SubwordLogic

open NamedFormula

universe u v w z

/-- **First-order logic of the scattered-subword ordering.** For a finite alphabet `A`,
the word domain is `List A`. The pure language has only the subword relation and logical
equality; `basicLanguage A` additionally names every word by itself. Subword inclusion is
equivalent to inserting arbitrary words before, between and after the letters.

The truth problems are membership in `pureTruth A` and `basicTruth A`, using
`FirstOrder.Language.completeTheory`; the alphabet remains a parameter. The named syntax
counts all distinct variable names in terms and binders, including free occurrences and
vacuous binders. Repeated names count once. Its nonprenex alternation fragments satisfy the
clauses below. Opposite-polarity quantifiers require `2 ≤ n`, correcting the printed `0 < n`
bound: no existential formula is in `Π₁` and no universal formula is in `Σ₁`. Every `Σ₂`
formula is logically equivalent to an existential block followed by a universal block and a
quantifier-free matrix. Either block may be empty. No nonemptiness assumption on the alphabet
is needed, since the empty word always belongs to the domain.

Source: P. Karandikar and P. Schnoebelen, "Decidability in the logic of subsequences and
supersequences", FSTTCS 2015, pp. 84–97, doi:10.4230/LIPIcs.FSTTCS.2015.84,
https://arxiv.org/abs/1510.03994v1, §2, with the corrected cross-quantifier bounds above.
See also S. Halfon, P. Schnoebelen and G. Zetzsche, "Decidability, complexity, and
expressiveness of first-order logic over the subword ordering", LICS 2017,
doi:10.1109/LICS.2017.8005141, https://arxiv.org/abs/1701.07470v2, §1, for the distinction
between the pure and basic truth problems. -/
public theorem_wanted subwordLogic_specification (A : Type u) [Finite A]
    (V : Type v) [DecidableEq V] :
    letI : pureLanguage.Structure (List A) := wordStructure A
    letI : (basicLanguage A).Structure (List A) :=
      @Language.sumStructure pureLanguage (Language.constantsOn (List A)) (List A)
        (wordStructure A) (Language.constantsOn.structure id)
    (∀ u v : List A,
      (wordStructure A).RelMap Language.orderRel.le ![u, v] ↔ List.Sublist u v) ∧
    (∀ u v : List A, List.Sublist u v ↔
      ∃ gaps : Fin (u.length + 1) → List A,
        v = (List.ofFn (fun i : Fin u.length => gaps i.castSucc ++ [u.get i])).flatten ++
          gaps (Fin.last u.length)) ∧
    (∀ u : List A,
      (Language.con pureLanguage u : (basicLanguage A).Constants).term.realize
        (fun _ : Empty => []) = u) ∧
    (∀ φ : pureLanguage.Sentence, φ ∈ pureTruth A ↔ φ.Realize (List A)) ∧
    (∀ φ : (basicLanguage A).Sentence, φ ∈ basicTruth A ↔ φ.Realize (List A)) ∧
    (∀ (L : Language.{w, z}) (n : ℕ) (s : Prefix) (t t' : L.Term V),
      (NamedFormula.equal t t').names = t.varFinset ∪ t'.varFinset ∧
      (NamedFormula.equal t t').InFragment s n) ∧
    (∀ (L : Language.{w, z}) (n : ℕ) (s : Prefix) (k : ℕ)
      (r : L.Relations k) (ts : Fin k → L.Term V),
      (NamedFormula.rel r ts).names = Finset.univ.biUnion (fun i => (ts i).varFinset) ∧
      (NamedFormula.rel r ts).InFragment s n) ∧
    (∀ (L : Language.{w, z}) (n : ℕ) (s : Prefix)
      (φ ψ : NamedFormula L V) (x : V),
      (φ.IsFiniteVariable n ↔ φ.names.card ≤ n) ∧
      (NamedFormula.neg φ).names = φ.names ∧
      (NamedFormula.and φ ψ).names = φ.names ∪ ψ.names ∧
      (NamedFormula.ex x φ).names = insert x φ.names ∧
      (NamedFormula.all x φ).names = insert x φ.names ∧
      ((NamedFormula.neg φ).InFragment s n ↔ φ.InFragment s.dual n) ∧
      ((NamedFormula.and φ ψ).InFragment s n ↔
        φ.InFragment s n ∧ ψ.InFragment s n) ∧
      ((NamedFormula.ex x φ).InFragment .sigma n ↔ 0 < n ∧ φ.InFragment .sigma n) ∧
      ((NamedFormula.ex x φ).InFragment .pi n ↔ 2 ≤ n ∧ φ.InFragment .sigma (n - 1)) ∧
      ((NamedFormula.all x φ).InFragment .pi n ↔ 0 < n ∧ φ.InFragment .pi n) ∧
      ((NamedFormula.all x φ).InFragment .sigma n ↔ 2 ≤ n ∧ φ.InFragment .pi (n - 1))) ∧
    (∀ (L : Language.{w, z}) (φ : NamedFormula L V), φ.InFragment .sigma 2 →
      ∃ (e a : ℕ) (θ : L.BoundedFormula (V ⊕ Fin e) a),
        θ.IsQF ∧ Language.Theory.Iff (∅ : L.Theory) φ.toFormula
          ((Language.BoundedFormula.relabel (β := V) (n := e) id θ.alls).exs))

end FirstOrder.SubwordLogic
