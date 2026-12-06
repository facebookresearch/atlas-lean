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

/-- **Propositional evaluation.** Evaluate a formula propositionally, treating atoms and whole modal
subformulas as independent atoms. -/
def propositionalEval (v : Formula ℕ → Prop) : Formula ℕ → Prop
  | .atom n => v (.atom n)
  | .false => False
  | .not φ => ¬propositionalEval v φ
  | .or φ ψ => propositionalEval v φ ∨ propositionalEval v ψ
  | .triangle op args => v (.triangle op args)

/-- **Uniform substitution.** Substitute formulas for propositional variables. -/
def substitute (σ : ℕ → Formula ℕ) : Formula ℕ → Formula ℕ
  | .atom n => σ n
  | .false => .false
  | .not φ => .not (substitute σ φ)
  | .or φ ψ => .or (substitute σ φ) (substitute σ ψ)
  | .triangle op args => .triangle op (fun i => substitute σ (args i))

/-- **Normal binary-diamond logics.** A normal binary-diamond logic contains propositional
tautologies and the finite-join and bottom laws, and is closed under modus ponens, substitution, and
monotonicity in each input. -/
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

/-- **Associativity axiom.** The associativity axiom `(p ∘ q) ∘ r ↔ p ∘ (q ∘ r)` on three distinct
propositional variables. -/
def associativityAxiom : Formula ℕ :=
  Proposition.iff (binaryDiamond (binaryDiamond (.atom 0) (.atom 1)) (.atom 2))
    (binaryDiamond (.atom 0) (binaryDiamond (.atom 1) (.atom 2)))

/-- **Associative normal modal logic.** A set of formulas in the binary-diamond language is an
associative normal modal logic when it is a normal modal logic (`IsNormal`) that contains the
associativity axiom `(p ∘ q) ∘ r ↔ p ∘ (q ∘ r)`.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Definition 2.1, numbered as in
https://arxiv.org/abs/2506.16366v2. -/
def IsAssociativeNormal (L : Set (Formula ℕ)) : Prop :=
  IsNormal L ∧ associativityAxiom ∈ L

/-- **Term evaluation in a Boolean semigroup.** Interpret a formula as a term in an associative
Boolean algebra with a normal operator. -/
def algebraEval {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A) (v : ℕ → A) :
    Formula ℕ → A
  | .atom n => v n
  | .false => ⊥
  | .not φ => (algebraEval B v φ)ᶜ
  | .or φ ψ => algebraEval B v φ ⊔ algebraEval B v ψ
  | .triangle _ args => B.product (algebraEval B v (args false))
      (algebraEval B v (args true))

/-- **Validity in a Boolean semigroup.** An algebra validates a formula when its term interpretation
is top under every valuation. -/
def AlgebraValid {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A)
    (φ : Formula ℕ) : Prop :=
  ∀ v : ℕ → A, algebraEval B v φ = ⊤

/-- **The variety of a logic.** The variety `V_L`: associative Boolean algebras with operators
validating every formula of `L`. Its carriers, like the carriers in `K2` and `AK2`, range over
universe zero. -/
def InVariety (L : Set (Formula ℕ)) {A : Type} [BooleanAlgebra A]
    (B : BooleanSemigroup A) : Prop :=
  ∀ φ ∈ L, AlgebraValid B φ

/-- **Validity in the variety of a logic.** Validity of a formula throughout the variety of
associative BAOs validating `L`. -/
def VarietyValid (L : Set (Formula ℕ)) (φ : Formula ℕ) : Prop :=
  ∀ (A : Type) [BooleanAlgebra A] (B : BooleanSemigroup A),
    InVariety L B → AlgebraValid B φ

/-- **Equations.** An equation is a pair of terms in the Boolean-algebra-with-operator language.
Truth and meet are derived from falsehood, complement, and join. -/
abbrev Equation := Formula ℕ × Formula ℕ

/-- **Equational theory of the variety of a logic.** The equational theory of `V_L`, with both terms
evaluated under the same valuation. -/
def EquationalTheory (L : Set (Formula ℕ)) (e : Equation) : Prop :=
  ∀ (A : Type) [BooleanAlgebra A] (B : BooleanSemigroup A), InVariety L B →
    ∀ v : ℕ → A, algebraEval B v e.1 = algebraEval B v e.2

/-- **Formula to equation.** Translate a formula to the equation asserting that its value is top. -/
def formulaToEquation (φ : Formula ℕ) : Equation := (φ, .not .false)

/-- **Equation to formula.** Translate an equation to the bi-implication of its two terms. -/
def equationToFormula (e : Equation) : Formula ℕ := Proposition.iff e.1 e.2

/-- **Formula codes.** A structural natural-number encoding of formulas, with distinct constructor
tags. -/
def formulaCode : Formula ℕ → ℕ
  | .atom n => Nat.pair 0 n
  | .false => Nat.pair 1 0
  | .not φ => Nat.pair 2 (formulaCode φ)
  | .or φ ψ => Nat.pair 3 (Nat.pair (formulaCode φ) (formulaCode ψ))
  | .triangle _ args => Nat.pair 4 (Nat.pair (formulaCode (args false))
      (formulaCode (args true)))

/-- **Equation codes.** Encode an equation by pairing the codes of its two terms. -/
def equationCode (e : Equation) : ℕ := Nat.pair (formulaCode e.1) (formulaCode e.2)

/-- **Decidable logic.** Decidability means a total computable Boolean test on formula codes,
correct on all formulas; behavior on codes that do not encode formulas is immaterial. -/
def LogicDecidable (L : Set (Formula ℕ)) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧ ∀ φ, d (formulaCode φ) = true ↔ φ ∈ L

/-- **Decidable equational theory.** Decidability of the equational theory means a total computable
test on equation codes. -/
def EquationalTheoryDecidable (L : Set (Formula ℕ)) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧
    ∀ e, d (equationCode e) = true ↔ EquationalTheory L e

/-- **Effective equivalence of a logic and its equational theory.** Computable translations
on codes between formulas and equations preserve validity in both directions. -/
def EffectiveEquivalence (L : Set (Formula ℕ)) : Prop :=
  ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧
    (∀ φ, f (formulaCode φ) = equationCode (formulaToEquation φ)) ∧
    (∀ e, g (equationCode e) = formulaCode (equationToFormula e)) ∧
    (∀ φ, φ ∈ L ↔ EquationalTheory L (formulaToEquation φ)) ∧
    (∀ e, EquationalTheory L e ↔ equationToFormula e ∈ L)

/-- **The powerset-union frame.** The frame on subsets of the natural numbers induced by union. -/
def powersetUnionFrame : Frame (Set ℕ) := Frame.ofRelation (fun x y z => x = y ∪ z)

/-- **The logic of the powerset-union frame.** The formulas valid on the powerset-union
frame. -/
def powersetUnionLogic : Set (Formula ℕ) :=
  {φ | φ.valid (Cslib.Logic.Modal.modelsOfFrame powersetUnionFrame)}

/-- **`AK₂` is the least associative normal modal logic.** The formulas valid on every
associative frame (`AK2`, with carriers in universe zero) form an associative normal modal logic,
and every associative normal modal logic contains them; that is,
`AK₂ = K₂ ⊕ (p ∘ q) ∘ r ↔ p ∘ (q ∘ r)` is sound and complete for the class of associative
frames, by canonicity of the Sahlqvist associativity axiom.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Definition 2.1 and the remark after Definition 2.6 that
`AK₂ = Log(A)`, numbered as in
https://arxiv.org/abs/2506.16366v2. -/
theorem_wanted ak2_isLeast :
    IsLeast {L : Set (Formula ℕ) | IsAssociativeNormal L} {φ | AK2.{0, 0} φ}

/-- **Associative logics are the normal extensions of `AK₂`.** A normal binary-diamond logic
contains the associativity axiom exactly when it contains every formula valid on all associative
frames (`AK2`, with carriers in universe zero).

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Definition 2.1 (a normal modal logic is associative if it
contains the associativity axiom, that is, if it contains `AK₂`), numbered as in
https://arxiv.org/abs/2506.16366v2. -/
theorem_wanted isAssociativeNormal_iff (L : Set (Formula ℕ)) :
    IsAssociativeNormal L ↔ IsNormal L ∧ {φ | AK2.{0, 0} φ} ⊆ L

/-- **Algebraic completeness of associative normal modal logics.** Every associative normal
modal logic `L` is sound and complete for the variety `V_L` of associative Boolean algebras with
operators validating it: `φ ∈ L` exactly when every such algebra (with carrier in universe zero)
interprets `φ` as top under every valuation. No nontriviality condition is imposed on the
algebras, so inconsistent logics are included.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; the paragraph before Proposition 2.3 and the first item of
Proposition 2.3, numbered as in
https://arxiv.org/abs/2506.16366v2. -/
theorem_wanted mem_iff_varietyValid (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L)
    (φ : Formula ℕ) : φ ∈ L ↔ VarietyValid L φ

/-- **Effective translation between a logic and its equational theory.** For an associative
normal modal logic `L`, the translations `φ ↦ (φ ≈ ⊤)` and `(s ≈ t) ↦ (s ↔ t)` are computable
on codes and preserve validity in both directions: `φ ∈ L` exactly when `φ ≈ ⊤` holds in `V_L`,
and `s ≈ t` holds in `V_L` exactly when `s ↔ t ∈ L`.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Proposition 2.3, numbered as in
https://arxiv.org/abs/2506.16366v2. -/
theorem_wanted effectiveEquivalence_of_isAssociativeNormal (L : Set (Formula ℕ))
    (hL : IsAssociativeNormal L) : EffectiveEquivalence L

/-- **Decidability of an associative logic and of its equational theory.** An associative
normal modal logic `L` is decidable exactly when the equational theory of its variety `V_L` is
decidable, both on natural-number codes.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Proposition 2.3 (the final sentence), numbered as in
https://arxiv.org/abs/2506.16366v2. -/
theorem_wanted logicDecidable_iff (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L) :
    LogicDecidable L ↔ EquationalTheoryDecidable L

end AssociativeModalLogic.Wanted
