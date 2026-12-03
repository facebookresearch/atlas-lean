/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.AssociativeModalLogic
public import Mathlib.Computability.Partrec
public import Mathlib.Order.Bounds.Defs

/-!
# Associative normal modal logic

Syntactic normality, algebraic semantics, and effective translations between formulas
and equations for the existing binary-diamond language and Boolean semigroups.
-/

@[expose] public section

namespace AssociativeModalLogic.Wanted

open Cslib.Logic.Modal (Proposition)

/-- Propositional evaluation, treating atoms and whole modal subformulas as independent atoms. -/
def propositionalEval (v : Formula ℕ → Prop) : Formula ℕ → Prop
  | .atom n => v (.atom n)
  | .false => False
  | .not φ => ¬propositionalEval v φ
  | .or φ ψ => propositionalEval v φ ∨ propositionalEval v ψ
  | .triangle op args => v (.triangle op args)

/-- Uniform substitution of formulas for propositional variables. -/
def substitute (σ : ℕ → Formula ℕ) : Formula ℕ → Formula ℕ
  | .atom n => σ n
  | .false => .false
  | .not φ => .not (substitute σ φ)
  | .or φ ψ => .or (substitute σ φ) (substitute σ ψ)
  | .triangle op args => .triangle op (fun i => substitute σ (args i))

/-- Normal binary-diamond logics contain propositional tautologies and the finite-join and
bottom laws, and are closed under modus ponens, substitution, and monotonicity in each input. -/
def IsNormal (L : Set (Formula ℕ)) : Prop :=
  (∀ φ, (∀ v, propositionalEval v φ) → φ ∈ L) ∧
  (∀ φ ψ χ, Proposition.iff (binaryDiamond (.or φ ψ) χ)
    (.or (binaryDiamond φ χ) (binaryDiamond ψ χ)) ∈ L) ∧
  (∀ φ ψ χ, Proposition.iff (binaryDiamond φ (.or ψ χ))
    (.or (binaryDiamond φ ψ) (binaryDiamond φ χ)) ∈ L) ∧
  (∀ φ, Proposition.iff (binaryDiamond .false φ) .false ∈ L) ∧
  (∀ φ, Proposition.iff (binaryDiamond φ .false) .false ∈ L) ∧
  (∀ φ ψ, φ ∈ L → Proposition.imp φ ψ ∈ L → ψ ∈ L) ∧
  (∀ (σ : ℕ → Formula ℕ) φ, φ ∈ L → substitute σ φ ∈ L) ∧
  (∀ φ ψ χ, Proposition.imp φ ψ ∈ L →
    Proposition.imp (binaryDiamond φ χ) (binaryDiamond ψ χ) ∈ L) ∧
  (∀ φ ψ χ, Proposition.imp φ ψ ∈ L →
    Proposition.imp (binaryDiamond χ φ) (binaryDiamond χ ψ) ∈ L)

/-- The associativity axiom on three distinct propositional variables. -/
def associativityAxiom : Formula ℕ :=
  Proposition.iff (binaryDiamond (binaryDiamond (.atom 0) (.atom 1)) (.atom 2))
    (binaryDiamond (.atom 0) (binaryDiamond (.atom 1) (.atom 2)))

/-- An associative normal modal logic contains the associativity axiom. -/
def IsAssociativeNormal (L : Set (Formula ℕ)) : Prop :=
  IsNormal L ∧ associativityAxiom ∈ L

/-- Interpret a formula as a term in an associative Boolean algebra with a normal operator. -/
def algebraEval {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A) (v : ℕ → A) :
    Formula ℕ → A
  | .atom n => v n
  | .false => ⊥
  | .not φ => (algebraEval B v φ)ᶜ
  | .or φ ψ => algebraEval B v φ ⊔ algebraEval B v ψ
  | .triangle _ args => B.product (algebraEval B v (args false))
      (algebraEval B v (args true))

/-- An algebra validates a formula when its term interpretation is top under every valuation. -/
def AlgebraValid {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A)
    (φ : Formula ℕ) : Prop :=
  ∀ v : ℕ → A, algebraEval B v φ = ⊤

/-- The variety `V_L`: associative Boolean algebras with operators validating every formula of
`L`. Its carriers, like the carriers in `K2` and `AK2`, range over universe zero. -/
def InVariety (L : Set (Formula ℕ)) {A : Type} [BooleanAlgebra A]
    (B : BooleanSemigroup A) : Prop :=
  ∀ φ ∈ L, AlgebraValid B φ

/-- Validity of a formula throughout the variety of associative BAOs validating `L`. -/
def VarietyValid (L : Set (Formula ℕ)) (φ : Formula ℕ) : Prop :=
  ∀ (A : Type) [BooleanAlgebra A] (B : BooleanSemigroup A),
    InVariety L B → AlgebraValid B φ

/-- An equation is a pair of terms in the Boolean-algebra-with-operator language. Truth and
meet are derived from falsehood, complement, and join. -/
abbrev Equation := Formula ℕ × Formula ℕ

/-- The equational theory of `V_L`, with both terms evaluated under the same valuation. -/
def EquationalTheory (L : Set (Formula ℕ)) (e : Equation) : Prop :=
  ∀ (A : Type) [BooleanAlgebra A] (B : BooleanSemigroup A), InVariety L B →
    ∀ v : ℕ → A, algebraEval B v e.1 = algebraEval B v e.2

/-- Translate a formula to the equation asserting that its value is top. -/
def formulaToEquation (φ : Formula ℕ) : Equation := (φ, .not .false)

/-- Translate an equation to the bi-implication of its two terms. -/
def equationToFormula (e : Equation) : Formula ℕ := Proposition.iff e.1 e.2

/-- A structural natural-number encoding of formulas, with distinct constructor tags. -/
def formulaCode : Formula ℕ → ℕ
  | .atom n => Nat.pair 0 n
  | .false => Nat.pair 1 0
  | .not φ => Nat.pair 2 (formulaCode φ)
  | .or φ ψ => Nat.pair 3 (Nat.pair (formulaCode φ) (formulaCode ψ))
  | .triangle _ args => Nat.pair 4 (Nat.pair (formulaCode (args false))
      (formulaCode (args true)))

/-- Encode an equation by pairing the codes of its two terms. -/
def equationCode (e : Equation) : ℕ := Nat.pair (formulaCode e.1) (formulaCode e.2)

/-- Decidability means a total computable Boolean test on formula codes, correct on all
formulas; behavior on codes that do not encode formulas is immaterial. -/
def LogicDecidable (L : Set (Formula ℕ)) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧ ∀ φ, d (formulaCode φ) = true ↔ φ ∈ L

/-- Decidability of the equational theory means a total computable test on equation codes. -/
def EquationalTheoryDecidable (L : Set (Formula ℕ)) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧
    ∀ e, d (equationCode e) = true ↔ EquationalTheory L e

/-- Effective translations preserve validity in both directions. -/
def EffectiveEquivalence (L : Set (Formula ℕ)) : Prop :=
  ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧
    (∀ φ, f (formulaCode φ) = equationCode (formulaToEquation φ)) ∧
    (∀ e, g (equationCode e) = formulaCode (equationToFormula e)) ∧
    (∀ φ, φ ∈ L ↔ EquationalTheory L (formulaToEquation φ)) ∧
    (∀ e, EquationalTheory L e ↔ equationToFormula e ∈ L)

/-- The frame on subsets of the natural numbers induced by union. -/
def powersetUnionFrame : Frame (Set ℕ) := Frame.ofRelation (fun x y z => x = y ∪ z)

/-- The formulas valid on the powerset-union frame. -/
def powersetUnionLogic : Set (Formula ℕ) :=
  {φ | φ.valid (Cslib.Logic.Modal.modelsOfFrame powersetUnionFrame)}

/--
`K2` is the least normal binary-diamond logic, and `AK2` is the least normal logic containing
associativity, equivalently the logic of all associative frames. A normal logic is associative
exactly when it contains `AK2`. Every associative normal logic `L` is sound and complete for
the variety `V_L` of associative Boolean algebras with normal binary operators validating it:
`φ ∈ L` exactly when every such algebra interprets `φ` as top under every valuation.
The translations `φ ↦ (φ ≈ ⊤)` and `(s ≈ t) ↦ (s ↔ t)` are computable and preserve validity,
so `L` is decidable exactly when the equational theory of `V_L` is decidable.

`BooleanSemigroup` supplies additivity in each argument, both bottom laws, and associativity.
For an associative frame, its existing `Frame.complexAlgebra` interprets formulas as their
sets of satisfying worlds. `Frame.ofRelation` also covers multivalued operations by taking
`R x y z := x ∈ product y z`; `Frame.ofSemigroup` covers single-valued semigroup operations.
In particular, union gives an associative frame on `Set ℕ`, with logic `powersetUnionLogic`.
The associativity axiom is valid on precisely the associative frames, the correspondence
underlying its Sahlqvist completeness.

The countably infinite variable set is `ℕ`. CSLib's falsehood constructor is a conservative
definitional extension: falsehood is expressible as `¬(p ∨ ¬p)`. Implication, bi-implication,
truth, and meet are derived connectives. All carriers are in universe zero; no nontriviality
condition is imposed on Boolean algebras, so inconsistent logics are included.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Definitions 2.1, 2.2, 2.4 and 2.6, Remarks 2.5 and 2.7,
Proposition 2.3, and the Sahlqvist completeness discussion, numbered as in
https://arxiv.org/abs/2506.16366v2.
-/
theorem_wanted least_normal_logics :
    IsLeast {L : Set (Formula ℕ) | IsNormal L} {φ | K2.{0, 0} φ} ∧
    IsLeast {L : Set (Formula ℕ) | IsAssociativeNormal L} {φ | AK2.{0, 0} φ} ∧
    (∀ L : Set (Formula ℕ), IsAssociativeNormal L ↔
      IsNormal L ∧ {φ | AK2.{0, 0} φ} ⊆ L) ∧
    (∀ (L : Set (Formula ℕ)), IsAssociativeNormal L →
      (∀ φ, φ ∈ L ↔ VarietyValid L φ) ∧
      EffectiveEquivalence L ∧ (LogicDecidable L ↔ EquationalTheoryDecidable L)) ∧
    (∀ (X : Type) (F : Frame X) (h : Frame.IsAssociative F) (v : ℕ → Set X)
      (φ : Formula ℕ), algebraEval (Frame.complexAlgebra F h) v φ =
        {x | Cslib.Logic.Modal.Satisfies ⟨F, fun x n => x ∈ v n⟩ x φ}) ∧
    (∀ (X : Type) (F : Frame X),
      associativityAxiom.valid (Cslib.Logic.Modal.modelsOfFrame F) ↔ Frame.IsAssociative F) ∧
    Frame.IsAssociative powersetUnionFrame

end AssociativeModalLogic.Wanted
