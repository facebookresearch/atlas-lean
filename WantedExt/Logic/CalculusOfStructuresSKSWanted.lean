/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted

/-!
# The deep-inference system SKS

This module gives the source's free syntax for the calculus of structures, including separate
atoms and formula variables, De Morgan duality, one-hole contexts, rule instances under atom
renaming and formula substitution, equality modulo the structural congruence, and alternating
CoS derivations. It defines the atomic systems `ks` and `sks`, their general-rule counterparts
`ksg` and `sksg`, and states their general and ground-fragment completeness results.

The existing `Cslib.Logic.PL.Proposition` is not reused: its primitive implication, defined
negation, and single class of substitutable atoms do not model the source's units, involutive
atomic negation, and distinction between renamed atoms and substituted formula variables.

## References

* [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
  (Definitions 2.3, 2.5, 2.6, 2.8, 2.10 and 2.13; Figures 1–3;
  Theorem 2.15)][bruscoli2009proof].
-/

@[expose] public section

namespace MathlibExt.Logic.CalculusOfStructuresSKSWanted

/-- A sign records one member of an involutive pair of atoms or formula variables.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.3, pp. 3–4)][bruscoli2009proof]. -/
public inductive Sign where
  | positive
  | negative
  deriving DecidableEq

namespace Sign

/-- The fixed-point-free involution on signs.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.3, pp. 3–4)][bruscoli2009proof]. -/
public def dual : Sign → Sign
  | .positive => .negative
  | .negative => .positive

end Sign

/-- Formulas of the calculus of structures, with separate atom and formula-variable types.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.3, pp. 3–4)][bruscoli2009proof]. -/
public inductive Formula (Atom Var : Type) where
  | falsum
  | verum
  | atom (sign : Sign) (name : Atom)
  | variable (sign : Sign) (name : Var)
  | disjunction (left right : Formula Atom Var)
  | conjunction (left right : Formula Atom Var)
  deriving DecidableEq

namespace Formula

/-- The De Morgan dual swaps the units and connectives and flips every sign.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.3, pp. 3–4)][bruscoli2009proof]. -/
public def dual : Formula Atom Var → Formula Atom Var
  | .falsum => .verum
  | .verum => .falsum
  | .atom sign name => .atom sign.dual name
  | .variable sign name => .variable sign.dual name
  | .disjunction left right => .conjunction left.dual right.dual
  | .conjunction left right => .disjunction left.dual right.dual

/-- Formula size is the number of unit, atom, and formula-variable occurrences.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.3, p. 3)][bruscoli2009proof]. -/
public def size : Formula Atom Var → Nat
  | .falsum | .verum | .atom _ _ | .variable _ _ => 1
  | .disjunction left right | .conjunction left right => left.size + right.size

/-- A formula is ground when it contains no formula-variable occurrences.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.3, p. 3)][bruscoli2009proof]. -/
public def Ground : Formula Atom Var → Prop
  | .falsum | .verum | .atom _ _ => True
  | .variable _ _ => False
  | .disjunction left right | .conjunction left right => left.Ground ∧ right.Ground

/-- Rename atoms while preserving their involutive pairing.

A positive representative may be renamed to either sign of a target atom; its dual is renamed
to the dual target. Formula variables are unchanged.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.5, p. 4)][bruscoli2009proof]. -/
public def rename (ρ : Atom → Sign × Atom') : Formula Atom Var → Formula Atom' Var
  | .falsum => .falsum
  | .verum => .verum
  | .atom .positive name => .atom (ρ name).1 (ρ name).2
  | .atom .negative name => .atom (ρ name).1.dual (ρ name).2
  | .variable sign name => .variable sign name
  | .disjunction left right => .disjunction (left.rename ρ) (right.rename ρ)
  | .conjunction left right => .conjunction (left.rename ρ) (right.rename ρ)

/-- Substitute formulas for formula variables, sending a dual variable to the dual formula.

Atoms are unchanged, so substitution remains distinct from atom renaming.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.5, p. 4)][bruscoli2009proof]. -/
public def substitute (σ : Var → Formula Atom Var') : Formula Atom Var → Formula Atom Var'
  | .falsum => .falsum
  | .verum => .verum
  | .atom sign name => .atom sign name
  | .variable .positive name => σ name
  | .variable .negative name => (σ name).dual
  | .disjunction left right => .disjunction (left.substitute σ) (right.substitute σ)
  | .conjunction left right => .conjunction (left.substitute σ) (right.substitute σ)

/-- Boolean evaluation, with a negative atom or variable interpreted as Boolean negation.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.3 and Theorem 2.15, pp. 3 and 7)][bruscoli2009proof]. -/
public def eval (atomValue : Atom → Bool) (variableValue : Var → Bool) :
    Formula Atom Var → Bool
  | .falsum => false
  | .verum => true
  | .atom .positive name => atomValue name
  | .atom .negative name => !(atomValue name)
  | .variable .positive name => variableValue name
  | .variable .negative name => !(variableValue name)
  | .disjunction left right => left.eval atomValue variableValue ||
      right.eval atomValue variableValue
  | .conjunction left right => left.eval atomValue variableValue &&
      right.eval atomValue variableValue

/-- A formula is valid when every Boolean valuation makes it true.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10 and Theorem 2.15, pp. 6–7)][bruscoli2009proof]. -/
public def Valid (formula : Formula Atom Var) : Prop :=
  ∀ atomValue variableValue, formula.eval atomValue variableValue = true

/-- The implication from `premise` to `conclusion` is valid under every valuation.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public def ValidImplication (premise conclusion : Formula Atom Var) : Prop :=
  ∀ atomValue variableValue,
    premise.eval atomValue variableValue = true →
      conclusion.eval atomValue variableValue = true

end Formula

/-- A one-hole context records one distinguished formula position.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.3, pp. 3–4)][bruscoli2009proof]. -/
public inductive Context (Atom Var : Type) where
  | hole
  | disjunctionLeft (context : Context Atom Var) (right : Formula Atom Var)
  | disjunctionRight (left : Formula Atom Var) (context : Context Atom Var)
  | conjunctionLeft (context : Context Atom Var) (right : Formula Atom Var)
  | conjunctionRight (left : Formula Atom Var) (context : Context Atom Var)
  deriving DecidableEq

namespace Context

/-- Fill the unique hole of a context with a formula.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.3, pp. 3–4)][bruscoli2009proof]. -/
public def fill : Context Atom Var → Formula Atom Var → Formula Atom Var
  | .hole, formula => formula
  | .disjunctionLeft context right, formula =>
      .disjunction (context.fill formula) right
  | .disjunctionRight left context, formula =>
      .disjunction left (context.fill formula)
  | .conjunctionLeft context right, formula =>
      .conjunction (context.fill formula) right
  | .conjunctionRight left context, formula =>
      .conjunction left (context.fill formula)

/-- Context size counts all unit, atom, and variable occurrences outside the hole.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.3, p. 4)][bruscoli2009proof]. -/
public def size : Context Atom Var → Nat
  | .hole => 0
  | .disjunctionLeft context right | .conjunctionLeft context right =>
      context.size + right.size
  | .disjunctionRight left context | .conjunctionRight left context =>
      left.size + context.size

end Context

/-- The structural equality of CoS formulas.

It is the congruence generated by commutativity and associativity of both connectives and the
four unit equations shown in Figure 1.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.8 and Figure 1, p. 5)][bruscoli2009proof]. -/
public inductive Formula.Equivalent : Formula Atom Var → Formula Atom Var → Prop where
  | refl (formula) : Equivalent formula formula
  | symm {left right} : Equivalent left right → Equivalent right left
  | trans {left middle right} :
      Equivalent left middle → Equivalent middle right → Equivalent left right
  | disjunction_comm (left right) :
      Equivalent (.disjunction left right) (.disjunction right left)
  | conjunction_comm (left right) :
      Equivalent (.conjunction left right) (.conjunction right left)
  | disjunction_assoc (left middle right) :
      Equivalent (.disjunction (.disjunction left middle) right)
        (.disjunction left (.disjunction middle right))
  | conjunction_assoc (left middle right) :
      Equivalent (.conjunction (.conjunction left middle) right)
        (.conjunction left (.conjunction middle right))
  | disjunction_falsum (formula) :
      Equivalent (.disjunction formula .falsum) formula
  | conjunction_verum (formula) :
      Equivalent (.conjunction formula .verum) formula
  | verum_disjunction_verum :
      Equivalent (.disjunction (.verum : Formula Atom Var) .verum) .verum
  | falsum_conjunction_falsum :
      Equivalent (.conjunction (.falsum : Formula Atom Var) .falsum) .falsum
  | context (context : Context Atom Var) {left right} :
      Equivalent left right → Equivalent (context.fill left) (context.fill right)

/-- A CoS inference rule is a premise/conclusion pair of formula schemes.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.6, p. 4)][bruscoli2009proof]. -/
public structure Rule where
  premise : Formula Nat Nat
  conclusion : Formula Nat Nat
  deriving DecidableEq

/-- A CoS system is a finite set of inference rules.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public abbrev System := Finset Rule

namespace Rule

/-- `Instance rule premise conclusion` means that simultaneous atom renaming and formula-variable
substitution turn `rule` into the displayed premise/conclusion pair.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definitions 2.5 and 2.6, p. 4)][bruscoli2009proof]. -/
public def Instance (rule : Rule) (premise conclusion : Formula Nat Nat) : Prop :=
  ∃ ρ : Nat → Sign × Nat, ∃ σ : Nat → Formula Nat Nat,
    premise = (rule.premise.rename ρ).substitute σ ∧
      conclusion = (rule.conclusion.rename ρ).substitute σ

end Rule

/-- An inference step applies an instance of a system rule at an arbitrary context depth.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.6, p. 4)][bruscoli2009proof]. -/
public def InferenceStep (system : System) (premise conclusion : Formula Nat Nat) : Prop :=
  ∃ rule ∈ system, ∃ instancePremise instanceConclusion,
    rule.Instance instancePremise instanceConclusion ∧
      ∃ context : Context Nat Nat,
        premise = context.fill instancePremise ∧
          conclusion = context.fill instanceConclusion

/-- Raw checkable data for a CoS derivation.

The Boolean list labels each edge of `formulas`: `true` denotes structural equality and `false`
denotes a step from the finite system.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public structure RawDerivation where
  formulas : List (Formula Nat Nat)
  equalitySteps : List Bool
  deriving DecidableEq

namespace RawDerivation

/-- Adjacent step labels alternate between equality and system-rule steps.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public def Alternates : List Bool → Prop
  | [] | [_] => True
  | first :: second :: rest => first ≠ second ∧ Alternates (second :: rest)

/-- The formulas and labels form a well-typed chain of equality and inference steps.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public def ValidSteps (system : System) : List (Formula Nat Nat) → List Bool → Prop
  | [_], [] => True
  | premise :: conclusion :: rest, isEquality :: kinds =>
      (if isEquality then Formula.Equivalent premise conclusion
        else InferenceStep system premise conclusion) ∧
      ValidSteps system (conclusion :: rest) kinds
  | _, _ => False

/-- A raw certificate is a derivation in `system` when its edges are valid and alternate.

A singleton formula is the length-zero derivation allowed by the source.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public def IsDerivation (derivation : RawDerivation) (system : System) : Prop :=
  ValidSteps system derivation.formulas derivation.equalitySteps ∧
    Alternates derivation.equalitySteps

/-- The premise of a raw derivation, defaulting to `verum` only on invalid empty data.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public def premise (derivation : RawDerivation) : Formula Nat Nat :=
  derivation.formulas.head?.getD .verum

/-- The conclusion of a raw derivation, defaulting to `verum` only on invalid empty data.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public def conclusion (derivation : RawDerivation) : Formula Nat Nat :=
  derivation.formulas.reverse.head?.getD .verum

/-- Derivation length is its number of labelled edges.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public def length (derivation : RawDerivation) : Nat := derivation.equalitySteps.length

/-- Derivation size is the total number of unit, atom, and variable occurrences in its formulas.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public def size (derivation : RawDerivation) : Nat :=
  derivation.formulas.foldl (fun total formula => total + formula.size) 0

/-- A derivation is ground when every formula in it is ground.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public def Ground (derivation : RawDerivation) : Prop :=
  ∀ formula ∈ derivation.formulas, formula.Ground

/-- A CoS proof is a derivation whose premise is `verum`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public def IsProof (derivation : RawDerivation) (system : System) : Prop :=
  derivation.IsDerivation system ∧ derivation.premise = .verum

end RawDerivation

/-- Atomic identity: `verum / (a ∨ dual a)`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def atomicIdentity : Rule :=
  let atom : Formula Nat Nat := .atom .positive 0
  ⟨.verum, .disjunction atom atom.dual⟩

/-- Atomic weakening: `falsum / a`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def atomicWeakening : Rule :=
  let atom : Formula Nat Nat := .atom .positive 0
  ⟨.falsum, atom⟩

/-- Atomic contraction: `(a ∨ a) / a`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def atomicContraction : Rule :=
  let atom : Formula Nat Nat := .atom .positive 0
  ⟨.disjunction atom atom, atom⟩

/-- Switch: `A ∧ (B ∨ C) / ((A ∧ B) ∨ C)`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figures 2–3, pp. 6–7)][bruscoli2009proof]. -/
public def switch : Rule :=
  let A : Formula Nat Nat := .variable .positive 0
  let B : Formula Nat Nat := .variable .positive 1
  let C : Formula Nat Nat := .variable .positive 2
  ⟨.conjunction A (.disjunction B C), .disjunction (.conjunction A B) C⟩

/-- Medial: `((A ∧ B) ∨ (C ∧ D)) / ((A ∨ C) ∧ (B ∨ D))`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def medial : Rule :=
  let A : Formula Nat Nat := .variable .positive 0
  let B : Formula Nat Nat := .variable .positive 1
  let C : Formula Nat Nat := .variable .positive 2
  let D : Formula Nat Nat := .variable .positive 3
  ⟨.disjunction (.conjunction A B) (.conjunction C D),
    .conjunction (.disjunction A C) (.disjunction B D)⟩

/-- Atomic cut: `(a ∧ dual a) / falsum`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def atomicCut : Rule :=
  let atom : Formula Nat Nat := .atom .positive 0
  ⟨.conjunction atom atom.dual, .falsum⟩

/-- Atomic coweakening: `a / verum`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def atomicCoweakening : Rule :=
  let atom : Formula Nat Nat := .atom .positive 0
  ⟨atom, .verum⟩

/-- Atomic cocontraction: `a / (a ∧ a)`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def atomicCocontraction : Rule :=
  let atom : Formula Nat Nat := .atom .positive 0
  ⟨atom, .conjunction atom atom⟩

/-- General identity: `verum / (A ∨ dual A)`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def identity : Rule :=
  let A : Formula Nat Nat := .variable .positive 0
  ⟨.verum, .disjunction A A.dual⟩

/-- General weakening: `falsum / A`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def weakening : Rule :=
  let A : Formula Nat Nat := .variable .positive 0
  ⟨.falsum, A⟩

/-- General contraction: `(A ∨ A) / A`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def contraction : Rule :=
  let A : Formula Nat Nat := .variable .positive 0
  ⟨.disjunction A A, A⟩

/-- General cut: `(A ∧ dual A) / falsum`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def cut : Rule :=
  let A : Formula Nat Nat := .variable .positive 0
  ⟨.conjunction A A.dual, .falsum⟩

/-- General coweakening: `A / verum`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def coweakening : Rule :=
  let A : Formula Nat Nat := .variable .positive 0
  ⟨A, .verum⟩

/-- General cocontraction: `A / (A ∧ A)`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def cocontraction : Rule :=
  let A : Formula Nat Nat := .variable .positive 0
  ⟨A, .conjunction A A⟩

/-- The analytic atomic system KS.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def ks : System :=
  {atomicIdentity, atomicWeakening, atomicContraction, switch, medial}

/-- The atomic system SKS extends KS with atomic cut, coweakening, and cocontraction.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def sks : System :=
  insert atomicCut (insert atomicCoweakening (insert atomicCocontraction ks))

/-- The analytic general-rule system KSg.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def ksg : System := {identity, weakening, contraction, switch}

/-- The general-rule system SKSg extends KSg with cut, coweakening, and cocontraction.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def sksg : System := insert cut (insert coweakening (insert cocontraction ksg))

/-- A system is analytic when it omits identity/cut and weakening/coweakening rules in the upward
(nonanalytic) direction, both in atomic and general form.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13, p. 6)][bruscoli2009proof]. -/
public def Analytic (system : System) : Prop :=
  cut ∉ system ∧ atomicCut ∉ system ∧ coweakening ∉ system ∧
    atomicCoweakening ∉ system

/-- A CoS system is complete when every valid formula has a proof.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Theorem 2.15, p. 7)][bruscoli2009proof]. -/
public def Complete (system : System) : Prop :=
  ∀ formula : Formula Nat Nat, formula.Valid →
    ∃ derivation, derivation.IsProof system ∧ derivation.conclusion = formula

/-- A CoS system is implicationally complete when every valid implication has a derivation from
its antecedent to its consequent.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public def ImplicationallyComplete (system : System) : Prop :=
  ∀ premise conclusion : Formula Nat Nat,
    Formula.ValidImplication premise conclusion →
      ∃ derivation, derivation.IsDerivation system ∧
        derivation.premise = premise ∧ derivation.conclusion = conclusion

/-- Completeness on the ground fragment requires a ground proof of every valid ground formula.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Theorem 2.15 and the ground-language sentence after it, p. 7)][bruscoli2009proof]. -/
public def GroundComplete (system : System) : Prop :=
  ∀ formula : Formula Nat Nat, formula.Ground → formula.Valid →
    ∃ derivation, derivation.IsProof system ∧ derivation.Ground ∧
      derivation.conclusion = formula

/-- Implicational completeness on the ground fragment requires a ground derivation for every
valid implication between ground formulas.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Theorem 2.15 and the ground-language sentence after it, p. 7)][bruscoli2009proof]. -/
public def GroundImplicationallyComplete (system : System) : Prop :=
  ∀ premise conclusion : Formula Nat Nat,
    premise.Ground → conclusion.Ground →
      Formula.ValidImplication premise conclusion →
        ∃ derivation, derivation.IsDerivation system ∧ derivation.Ground ∧
          derivation.premise = premise ∧ derivation.conclusion = conclusion

/-- **Completeness of KSg, SKSg, KS, and SKS.** SKSg and KSg prove every valid formula,
and SKSg derives every valid implication. On the ground fragment, SKS and KS prove every valid
ground formula, and SKS derives every valid implication between ground formulas.

For SKS and KS the source's statement is for ground formulas (p. 7, after Theorem 2.15).

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Theorem 2.15 (Brünnler) and the ground-language sentence after it, p. 7)]
[bruscoli2009proof]. -/
public theorem_wanted sksSystems_complete :
    Complete sksg ∧ Complete ksg ∧ GroundComplete sks ∧ GroundComplete ks ∧
      ImplicationallyComplete sksg ∧ GroundImplicationallyComplete sks

end MathlibExt.Logic.CalculusOfStructuresSKSWanted
