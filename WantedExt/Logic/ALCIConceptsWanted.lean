/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.ALC
public import Mathlib.Data.Set.Card

@[expose] public section

namespace Cslib.Logic.Modal.ALCIConceptsWanted

universe u v w d

/-- ALCI role expressions: a role name, or its formal inverse. -/
inductive RoleTerm (Role : Type v) where
  | forward (r : Role)
  | inverse (r : Role)

/-- ALCI concepts reuse ALC syntax over role expressions: concept names, falsity, negation and
disjunction, with the existing diamond (triangle) over a role expression giving existential
restriction along that role or its inverse. -/
abbrev ConceptI (ConceptName : Type u) (Role : Type v) :=
  ALC.Concept ConceptName (RoleTerm Role)

/-- ALCI interpretations reuse ALC interpretations over role expressions, with the inverse of
each role denoting the converse relation: the inverse is thereby determined by its role, not
independently interpreted. -/
structure InterpretationI (ConceptName : Type u) (Role : Type v) (Individual : Type w) where
  /-- The underlying ALC interpretation over role expressions. -/
  base : ALC.Interpretation.{u, v, w, d} ConceptName (RoleTerm Role) Individual
  /-- Each inverse denotes the converse of its role. -/
  inverse_law : ∀ r : Role,
    base.modal.toFrame.DiagonalInverse (RoleTerm.forward r) (RoleTerm.inverse r)

/-- Existential restriction over a role expression. -/
def existsI {ConceptName : Type u} {Role : Type v} (R : RoleTerm Role)
    (C : ConceptI ConceptName Role) : ConceptI ConceptName Role :=
  .triangle R (fun _ => C)

/-- Universal restriction over a role expression, as negated existential over the negated
concept. -/
def forAllI {ConceptName : Type u} {Role : Type v} (R : RoleTerm Role)
    (C : ConceptI ConceptName Role) : ConceptI ConceptName Role :=
  (existsI R C.not).not

/-- The semantics of ALCI concepts: an extension for every concept in every interpretation,
such that concept names denote the valuation, falsity is empty, negation and disjunction are
complement and union, and existential and universal restrictions over a role name use that
role's relation while restrictions over its inverse use the converse relation. -/
structure Semantics (ConceptName : Type u) (Role : Type v) where
  /-- The extension of a concept in an interpretation. -/
  extension : {Individual : Type w} →
    (I : InterpretationI.{u, v, w, d} ConceptName Role Individual) →
    ConceptI ConceptName Role → Set I.base.Domain
  /-- A concept name denotes its valuation. -/
  atom_extension : ∀ (Individual : Type w)
    (I : InterpretationI.{u, v, w, d} ConceptName Role Individual) (A : ConceptName),
    extension I (.atom A) = {d | I.base.modal.v d A}
  /-- Falsity denotes the empty set. -/
  false_extension : ∀ (Individual : Type w)
    (I : InterpretationI.{u, v, w, d} ConceptName Role Individual),
    extension I .false = ∅
  /-- Negation denotes complement. -/
  not_extension : ∀ (Individual : Type w)
    (I : InterpretationI.{u, v, w, d} ConceptName Role Individual)
    (C : ConceptI ConceptName Role), extension I (.not C) = (extension I C)ᶜ
  /-- Disjunction denotes union. -/
  or_extension : ∀ (Individual : Type w)
    (I : InterpretationI.{u, v, w, d} ConceptName Role Individual)
    (C D : ConceptI ConceptName Role),
    extension I (.or C D) = extension I C ∪ extension I D
  /-- Existential restriction over a role name uses that role's relation. -/
  exists_forward : ∀ (Individual : Type w)
    (I : InterpretationI.{u, v, w, d} ConceptName Role Individual)
    (r : Role) (C : ConceptI ConceptName Role),
    extension I (existsI (RoleTerm.forward r) C) =
      {d | ∃ e, I.base.modal.toFrame.diagonal (RoleTerm.forward r) d e ∧
        e ∈ extension I C}
  /-- Existential restriction over an inverse uses the converse relation. -/
  exists_inverse : ∀ (Individual : Type w)
    (I : InterpretationI.{u, v, w, d} ConceptName Role Individual)
    (r : Role) (C : ConceptI ConceptName Role),
    extension I (existsI (RoleTerm.inverse r) C) =
      {d | ∃ e, I.base.modal.toFrame.diagonal (RoleTerm.forward r) e d ∧
        e ∈ extension I C}
  /-- Universal restriction over a role name uses that role's relation. -/
  forall_forward : ∀ (Individual : Type w)
    (I : InterpretationI.{u, v, w, d} ConceptName Role Individual)
    (r : Role) (C : ConceptI ConceptName Role),
    extension I (forAllI (RoleTerm.forward r) C) =
      {d | ∀ e, I.base.modal.toFrame.diagonal (RoleTerm.forward r) d e →
        e ∈ extension I C}
  /-- Universal restriction over an inverse uses the converse relation. -/
  forall_inverse : ∀ (Individual : Type w)
    (I : InterpretationI.{u, v, w, d} ConceptName Role Individual)
    (r : Role) (C : ConceptI ConceptName Role),
    extension I (forAllI (RoleTerm.inverse r) C) =
      {d | ∀ e, I.base.modal.toFrame.diagonal (RoleTerm.forward r) e d →
        e ∈ extension I C}

/-- **ALCI concepts.** ALCI extends ALC by allowing a role name or its formal inverse in
existential and universal restrictions. Role expressions (`RoleTerm`) are role names or their
inverses; concepts (`ConceptI`) reuse ALC syntax over them, and interpretations
(`InterpretationI`) reuse ALC interpretations whose inverse roles denote converse relations
(`inverse_law`), so an inverse is never independently interpreted. The wanted data assign every
concept an extension in every interpretation: concept names denote the valuation, falsity the
empty set, negation and disjunction complement and union, and restrictions over a role use its
relation while restrictions over its inverse use the converse. Universal restrictions abbreviate
negated existentials over negated concepts.

Source: P. A. Bonatti, C. Lutz and F. Wolter, *The Complexity of Circumscription in Description
Logic*, JAIR 35 (2009), 717–773, [doi:10.1613/jair.2763](https://doi.org/10.1613/jair.2763),
§2, Figure 1 (p. 720) and the paragraph on the fragments of ALCQIO (p. 721). -/
def_wanted alciConcepts (ConceptName : Type u) (Role : Type v) :
    Semantics.{u, v, w, d} ConceptName Role

end Cslib.Logic.Modal.ALCIConceptsWanted
