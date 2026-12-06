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
public import CSLibExt.Logic.AssociativeNormalModalLogicEffectiveEquivalenceOfIsAssociativeNormal

/-!
# Associative normal modal logic

Variety validity, decidability on codes, the powerset-union frame, and statements about
associative normal modal logics for the existing binary-diamond language and Boolean semigroups.
The definitions `IsNormal`, `associativityAxiom`, `IsAssociativeNormal`, `propositionalEval`,
`substitute`, `algebraEval`, `AlgebraValid`, `InVariety`, `Equation`, `EquationalTheory`,
`formulaToEquation`, `equationToFormula`, `formulaCode`, `equationCode` and
`EffectiveEquivalence` are defined in
`CSLibExt.Logic.AssociativeNormalModalLogicEffectiveEquivalenceOfIsAssociativeNormal`, and the
theorem `effectiveEquivalence_of_isAssociativeNormal` is proved there.
-/

@[expose] public section

namespace AssociativeModalLogic.Wanted

open Cslib.Logic.Modal (Proposition)

/-- **Validity in the variety of a logic.** Validity of a formula throughout the variety of
associative BAOs validating `L`. -/
def VarietyValid (L : Set (Formula ℕ)) (φ : Formula ℕ) : Prop :=
  ∀ (A : Type) [BooleanAlgebra A] (B : BooleanSemigroup A),
    InVariety L B → AlgebraValid B φ

/-- **Decidable logic.** Decidability means a total computable Boolean test on formula codes,
correct on all formulas; behavior on codes that do not encode formulas is immaterial. -/
def LogicDecidable (L : Set (Formula ℕ)) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧ ∀ φ, d (formulaCode φ) = true ↔ φ ∈ L

/-- **Decidable equational theory.** Decidability of the equational theory means a total computable
test on equation codes. -/
def EquationalTheoryDecidable (L : Set (Formula ℕ)) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧
    ∀ e, d (equationCode e) = true ↔ EquationalTheory L e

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
