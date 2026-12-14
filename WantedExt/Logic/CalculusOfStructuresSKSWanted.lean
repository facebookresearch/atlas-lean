/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Tactic.DeriveEncodable
import MathlibExt.Computability.BinaryNatEncoding

/-!
# The deep-inference system SKS

This module gives the source's free syntax for the calculus of structures, including separate
atoms and formula variables, De Morgan duality, one-hole contexts, rule instances under atom
renaming and formula substitution, equality modulo the structural congruence, and alternating
CoS derivations. It defines the atomic systems `ks` and `sks`, their general-rule counterparts
`ksg` and `sksg`, and states their completeness and proof-complexity results.

The existing `Cslib.Logic.PL.Proposition` is not reused: its primitive implication, defined
negation, and single class of substitutable atoms do not model the source's units, involutive
atomic negation, and distinction between renamed atoms and substituted formula variables.

## References

* [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
  (Definitions 2.1, 2.3, 2.5, 2.6, 2.8, 2.10 and 2.13; Figures 1–3; Remark 2.9;
  Theorem 2.15; Corollary 2.23; Remark 2.25)][bruscoli2009proof].
-/

@[expose] public section

namespace MathlibExt.Logic.CalculusOfStructuresSKSWanted

open Cslib.Complexity
open MetaMathlibExt

/-- A sign records one member of an involutive pair of atoms or formula variables.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.3, pp. 3–4)][bruscoli2009proof]. -/
public inductive Sign where
  | positive
  | negative
  deriving DecidableEq, Repr, Encodable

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
  deriving DecidableEq, Repr, Encodable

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

private def signedImage (sign : Sign) (image : Sign × Atom') : Sign × Atom' :=
  match sign with
  | .positive => image
  | .negative => (image.1.dual, image.2)

/-- Rename atoms while preserving their involutive pairing.

A positive representative may be renamed to either sign of a target atom; its dual is renamed
to the dual target. Formula variables are unchanged.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.5, p. 4)][bruscoli2009proof]. -/
public def rename (ρ : Atom → Sign × Atom') : Formula Atom Var → Formula Atom' Var
  | .falsum => .falsum
  | .verum => .verum
  | .atom sign name =>
      let image := signedImage sign (ρ name)
      .atom image.1 image.2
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

private def signedValue (value : Name → Bool) : Sign → Name → Bool
  | .positive, name => value name
  | .negative, name => !(value name)

/-- Boolean evaluation, with a negative atom or variable interpreted as Boolean negation.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.3 and Theorem 2.15, pp. 3 and 7)][bruscoli2009proof]. -/
public def eval (atomValue : Atom → Bool) (variableValue : Var → Bool) :
    Formula Atom Var → Bool
  | .falsum => false
  | .verum => true
  | .atom sign name => signedValue atomValue sign name
  | .variable sign name => signedValue variableValue sign name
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
  deriving DecidableEq, Repr, Encodable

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
  deriving DecidableEq, Repr, Encodable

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
  deriving DecidableEq, Repr, Encodable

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

private def bitstringEncodingOfEncodable (α : Type) [Encodable α] :
    BitstringEncoding α where
  encode value := BitstringEncoding.bitEncode (Encodable.encode value)
  decode bits :=
    (BitstringEncoding.bitDecode bits : Option Nat).bind Encodable.decode
  decode_encode value := by simp

private instance [Encodable Atom] [Encodable Var] :
    BitstringEncoding (Formula Atom Var) :=
  bitstringEncodingOfEncodable _

private instance : BitstringEncoding RawDerivation :=
  bitstringEncodingOfEncodable _

private abbrev positiveAtom (name : Nat) : Formula Nat Nat := .atom .positive name
private abbrev positiveVariable (name : Nat) : Formula Nat Nat := .variable .positive name

private abbrev atomA : Formula Nat Nat := positiveAtom 0
private abbrev variableA : Formula Nat Nat := positiveVariable 0
private abbrev variableB : Formula Nat Nat := positiveVariable 1
private abbrev variableC : Formula Nat Nat := positiveVariable 2
private abbrev variableD : Formula Nat Nat := positiveVariable 3

/-- Atomic identity: `verum / (a ∨ dual a)`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def atomicIdentity : Rule :=
  ⟨.verum, .disjunction atomA atomA.dual⟩

/-- Atomic weakening: `falsum / a`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def atomicWeakening : Rule := ⟨.falsum, atomA⟩

/-- Atomic contraction: `(a ∨ a) / a`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def atomicContraction : Rule :=
  ⟨.disjunction atomA atomA, atomA⟩

/-- Switch: `A ∧ (B ∨ C) / ((A ∧ B) ∨ C)`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figures 2–3, pp. 6–7)][bruscoli2009proof]. -/
public def switch : Rule :=
  ⟨.conjunction variableA (.disjunction variableB variableC),
    .disjunction (.conjunction variableA variableB) variableC⟩

/-- Medial: `((A ∧ B) ∨ (C ∧ D)) / ((A ∨ C) ∧ (B ∨ D))`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def medial : Rule :=
  ⟨.disjunction (.conjunction variableA variableB)
      (.conjunction variableC variableD),
    .conjunction (.disjunction variableA variableC)
      (.disjunction variableB variableD)⟩

/-- Atomic cut: `(a ∧ dual a) / falsum`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def atomicCut : Rule :=
  ⟨.conjunction atomA atomA.dual, .falsum⟩

/-- Atomic coweakening: `a / verum`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def atomicCoweakening : Rule := ⟨atomA, .verum⟩

/-- Atomic cocontraction: `a / (a ∧ a)`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 3, p. 7)][bruscoli2009proof]. -/
public def atomicCocontraction : Rule :=
  ⟨atomA, .conjunction atomA atomA⟩

/-- General identity: `verum / (A ∨ dual A)`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def identity : Rule :=
  ⟨.verum, .disjunction variableA variableA.dual⟩

/-- General weakening: `falsum / A`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def weakening : Rule := ⟨.falsum, variableA⟩

/-- General contraction: `(A ∨ A) / A`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def contraction : Rule :=
  ⟨.disjunction variableA variableA, variableA⟩

/-- General cut: `(A ∧ dual A) / falsum`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def cut : Rule :=
  ⟨.conjunction variableA variableA.dual, .falsum⟩

/-- General coweakening: `A / verum`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def coweakening : Rule := ⟨variableA, .verum⟩

/-- General cocontraction: `A / (A ∧ A)`.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.13 and Figure 2, p. 6)][bruscoli2009proof]. -/
public def cocontraction : Rule :=
  ⟨variableA, .conjunction variableA variableA⟩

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

/-- A CoS system is sound when every conclusion it proves is valid.

This is the soundness side of being a propositional proof system in Definition 2.1.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.1, p. 2)][bruscoli2009proof]. -/
public def Sound (system : System) : Prop :=
  ∀ derivation, derivation.IsProof system → derivation.conclusion.Valid

/-- A CoS system is implicationally complete when every valid implication has a derivation from
its antecedent to its consequent.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.10, p. 6)][bruscoli2009proof]. -/
public def ImplicationallyComplete (system : System) : Prop :=
  ∀ premise conclusion : Formula Nat Nat,
    Formula.ValidImplication premise conclusion →
      ∃ derivation, derivation.IsDerivation system ∧
        derivation.premise = premise ∧ derivation.conclusion = conclusion

/-- `simulator` p-simulates `simulated` when a polynomial-time certificate transformation sends
every proof to a proof of the same formula.

This uses CSLib's canonical `IsPolyTime`, matching Definition 2.1 rather than replacing
polynomial-time transformation by a proof-size bound.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.1 and Remark 2.2, p. 2)][bruscoli2009proof]. -/
public def PSimulates (simulator simulated : System) : Prop :=
  ∃ transform : RawDerivation → RawDerivation,
    IsPolyTime transform ∧
      ∀ derivation, derivation.IsProof simulated →
        (transform derivation).IsProof simulator ∧
          (transform derivation).conclusion = derivation.conclusion

/-- Two CoS systems are p-equivalent when each p-simulates the other.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Definition 2.1, p. 2)][bruscoli2009proof]. -/
public def PEquivalent (left right : System) : Prop :=
  PSimulates left right ∧ PSimulates right left

/-- A formula-equivalence decider runs in quadratic time when one Turing machine computes it and
its time bound on each formula pair is at most `c n² + c`, where `n` is the sum of formula sizes.
The atom and variable alphabets are finite, so the constant may absorb their fixed symbol
encodings, matching the source's unit-cost ordering of symbols.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Remark 2.9, pp. 5–6)][bruscoli2009proof]. -/
public def EquivalentDeciderRunsInQuadraticTime
    {Atom Var : Type} [Fintype Atom] [Fintype Var] [Encodable Atom] [Encodable Var]
    (decider : (Formula Atom Var × Formula Atom Var) → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInTime
      (BitstringEncoding.bitEncode :
        (Formula Atom Var × Formula Atom Var) → List Bool)
      (BitstringEncoding.bitEncode : Bool → List Bool) decider,
    ∃ c : Nat, ∀ input,
      machine.time (BitstringEncoding.bitEncode input).length ≤
        c * (input.1.size + input.2.size) ^ 2 + c

/-- **Structural formula equality is decidable in quadratic time.** For every pair of fixed finite
atom and variable alphabets, there is a Boolean decider for the congruence generated by Figure 1
whose running time is quadratic in the combined formula size.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Remark 2.9, pp. 5–6)][bruscoli2009proof]. -/
public theorem_wanted formulaEquivalent_quadratic
    (Atom Var : Type) [Fintype Atom] [Fintype Var] [Encodable Atom] [Encodable Var] :
    ∃ decider : (Formula Atom Var × Formula Atom Var) → Bool,
      EquivalentDeciderRunsInQuadraticTime decider ∧
        ∀ left right,
          decider (left, right) = true ↔ Formula.Equivalent left right

/-- **Completeness of KSg, SKSg, KS, and SKS.** All four systems prove every valid formula, and
SKSg and SKS derive every valid implication.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Theorem 2.15 (Brünnler), p. 7)][bruscoli2009proof]. -/
public theorem_wanted sksSystems_complete :
    Complete sksg ∧ Complete ksg ∧ Complete sks ∧ Complete ks ∧
      ImplicationallyComplete sksg ∧ ImplicationallyComplete sks

/-- **Atomic and general-rule systems are p-equivalent.** KS is p-equivalent to KSg, and SKS is
p-equivalent to SKSg.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Corollary 2.23, p. 10)][bruscoli2009proof]. -/
public theorem_wanted atomicAndGeneral_pEquivalent :
    PEquivalent ks ksg ∧ PEquivalent sks sksg

/-- **Robustness of implicationally complete CoS systems.** Any two sound, implicationally
complete systems in this fixed CoS language are p-equivalent.

Soundness excludes arbitrary finite rule sets that prove nontautologies, while implicational
completeness supplies completeness; `PSimulates` records the source's polynomial-time proof
transformation requirement using CSLib's canonical predicate.

Source: [P. Bruscoli and A. Guglielmi, “On the proof complexity of deep inference”
(Remark 2.25, p. 10, with Remark 4.13, p. 19)][bruscoli2009proof]. -/
public theorem_wanted implicationallyComplete_pEquivalent
    (left right : System) (leftSound : Sound left) (rightSound : Sound right)
    (leftComplete : ImplicationallyComplete left)
    (rightComplete : ImplicationallyComplete right) :
    PEquivalent left right

end MathlibExt.Logic.CalculusOfStructuresSKSWanted
