/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.ALC
public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Data.Finset.Basic

/-!
# Modal free description logics with non-rigid designators

The displayed concept fragment of Artale, Kontchakov, Mazzullo and Wolter,
*Non-rigid designators in modal and temporal free description logics*, KR 2024,
pp. 82–93, doi:10.24963/kr.2024/8, arXiv:2405.07656v2, Preliminaries.
Definite-description terms belong to the full language, outside this fragment.
-/

@[expose] public section

namespace Cslib.Logic.ModalFreeDescriptionWanted

open Cslib.Logic.Modal

universe u v

/-- Operator tags distinguish ordinary roles, the universal role, and `n` modalities.
Each name category is a separate tagged copy of `ℕ`; `Fin n` represents indices `1, …, n`
by subtracting one. -/
abbrev Operator (n : ℕ) := ℕ ⊕ (Unit ⊕ Fin n)

/-- ALC syntax with concept-name and nominal atoms and the extended operator signature.
Negation, intersection, union, implication, and diamond/box abbreviations use the existing
unary-modal syntax. Its falsity is definable as `A ⊓ ¬A`. -/
abbrev Concept (n : ℕ) := ALC.Concept (ℕ ⊕ ℕ) (Operator n)

/-- Existential role restriction, universal-role restriction, or modal possibility,
according to the operator tag. -/
def diamond {n : ℕ} (op : Operator n) (C : Concept n) : Concept n :=
  Cslib.Logic.HasDynamicDiamond.dynDiamond op C

/-- Universal restriction or modal necessity, dual to the corresponding diamond. -/
def box {n : ℕ} (op : Operator n) (C : Concept n) : Concept n :=
  (diamond op C.not).not

/-- The embedding of the existing ALC concepts into the extended language. -/
def ofALC (n : ℕ) : ALC.Concept ℕ ℕ → Concept n
  | .atom A => .atom (.inl A)
  | .false => .false
  | .not C => (ofALC n C).not
  | .or C D => (ofALC n C).or (ofALC n D)
  | .triangle r Cs => .triangle (.inl r) (fun j => ofALC n (Cs j))

/-- An ontology is a finite set of inclusions of extended concepts. -/
abbrev Ontology (n : ℕ) := Finset (ALC.Inclusion (ℕ ⊕ ℕ) (Operator n))

/-- A nonempty indexed Kripke frame; empty atom types discard valuations. -/
structure IndexedFrame (n : ℕ) (World : Type u) where
  nonempty_world : Nonempty World
  modality : Fin n → Cslib.Modal.KripkeModel World Empty

/-- A class of indexed frames, uniform in the world type. -/
abbrev FrameClass (n : ℕ) := {World : Type u} → IndexedFrame n World → Prop

/-- `Kⁿ` allows every indexed frame. -/
def kFrames (n : ℕ) : FrameClass.{u} n := fun {_} _ => True

/-- `S5ⁿ` requires each accessibility relation to be an equivalence relation. -/
def s5Frames (n : ℕ) : FrameClass.{u} n :=
  fun {_} F => ∀ i, Equivalence (F.modality i).rel

/-- The two domain regimes of the language. -/
inductive DomainRegime where
  | constant
  | expanding

/-- Worlds carry nonempty partial description-logic interpretations. An ambient carrier
makes individuals identical across worlds; local domains are subsets of that carrier.
Names may be undefined or change denotation, and distinct names need not denote distinct objects. -/
structure FreeModel (n : ℕ) (World : Type u) (Carrier : Type v) where
  frame : IndexedFrame n World
  domain : World → Set Carrier
  nonempty_domain : ∀ w, (domain w).Nonempty
  modal : (w : World) → Model {d // d ∈ domain w} (PFunctor.linear.{0, 0} ℕ) ℕ
  individual : (w : World) → ℕ → Option {d // d ∈ domain w}

/-- The ordinary ALC interpretation at a world, with no individual names in its signature.
The free model's partial individual-name map is kept separately. -/
def FreeModel.localALC {n : ℕ} {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) (w : World) : ALC.Interpretation ℕ ℕ Empty where
  Domain := {d // d ∈ M.domain w}
  nonempty_domain := (M.nonempty_domain w).to_subtype
  modal := M.modal w
  individual := Empty.elim

/-- Constant models use the whole carrier at every world; expanding models preserve domain
membership along every accessibility relation. -/
def FreeModel.HasDomains {n : ℕ} {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) : DomainRegime → Prop
  | .constant => ∀ w, M.domain w = Set.univ
  | .expanding => ∀ i w v, (M.frame.modality i).rel w v → M.domain w ⊆ M.domain v

/-- The semantic data for the concept fragment, with global ontology satisfaction and
satisfiability over a selected frame class and domain regime. -/
structure ModalFreeSemantics (n : ℕ) where
  satisfies : {World : Type u} → {Carrier : Type v} →
    FreeModel n World Carrier → World → Carrier → Concept n → Prop
  modelsOntology : {World : Type u} → {Carrier : Type v} →
    FreeModel n World Carrier → Ontology n → Prop
  satisfiable : FrameClass.{u} n → DomainRegime → Ontology n → Concept n → Prop
  satisfies_domain : ∀ {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) w d C, satisfies M w d C → d ∈ M.domain w
  satisfies_atom : ∀ {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) w d A,
    satisfies M w d (.atom (.inl A)) ↔
      ∃ hd : d ∈ M.domain w, (M.modal w).v ⟨d, hd⟩ A
  satisfies_nominal : ∀ {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) w d a,
    satisfies M w d (.atom (.inr a)) ↔
      ∃ hd : d ∈ M.domain w, M.individual w a = some ⟨d, hd⟩
  satisfies_false : ∀ {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) w d, ¬ satisfies M w d .false
  satisfies_not : ∀ {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) w d C,
    satisfies M w d C.not ↔ d ∈ M.domain w ∧ ¬ satisfies M w d C
  satisfies_or : ∀ {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) w d C D,
    satisfies M w d (C.or D) ↔ satisfies M w d C ∨ satisfies M w d D
  satisfies_and : ∀ {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) w d C D,
    satisfies M w d (C.and D) ↔ satisfies M w d C ∧ satisfies M w d D
  satisfies_role : ∀ {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) w d r C,
    satisfies M w d (diamond (.inl r) C) ↔
      ∃ (hd : d ∈ M.domain w) (e : {e // e ∈ M.domain w}),
        (M.modal w).toFrame.diagonal r ⟨d, hd⟩ e ∧ satisfies M w e.val C
  satisfies_universal : ∀ {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) w d C,
    satisfies M w d (diamond (.inr (.inl ())) C) ↔
      d ∈ M.domain w ∧ ∃ e ∈ M.domain w, satisfies M w e C
  satisfies_modal : ∀ {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) w d i C,
    satisfies M w d (diamond (.inr (.inr i)) C) ↔
      d ∈ M.domain w ∧ ∃ v, (M.frame.modality i).rel w v ∧ satisfies M v d C
  ontology_spec : ∀ {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) O,
    modelsOntology M O ↔
      ∀ g ∈ O, ∀ w d, satisfies M w d g.lhs → satisfies M w d g.rhs
  satisfiable_spec : ∀ (F : FrameClass.{u} n) regime O C,
    satisfiable F regime O C ↔
      ∃ (World : Type u) (Carrier : Type v) (M : FreeModel n World Carrier),
        F M.frame ∧ M.HasDomains regime ∧ modelsOntology M O ∧
          ∃ w d, satisfies M w d C
  alc_agrees : ∀ {World : Type u} {Carrier : Type v}
    (M : FreeModel n World Carrier) w (d : {d // d ∈ M.domain w}) (C : ALC.Concept ℕ ℕ),
    satisfies M w d.val (ofALC n C) ↔ Satisfies (M.localALC w).modal d C

/-- **Modal free description-logic semantics with non-rigid designators.** For each finite
number `n` of modalities, the language `MLⁿ_ALCOᵤ` over three disjoint countably infinite
name categories has the displayed concept semantics: partial world-dependent nominals,
current-domain Boolean operations and role restrictions, the universal role, and modal
diamonds retaining the same individual across accessible worlds. Both constant nonempty
domains and nonempty domains expanding along accessibility are included. Ontologies are
finite sets of inclusions satisfied at every world; concept satisfiability asks for a model
in the chosen frame class and domain regime satisfying the ontology globally and realizing
the concept somewhere. `kFrames n` and `s5Frames n` give the K and S5 instances. The local
ALC fragment agrees with the existing ALC interpretation. Universes specify the allowed
world and carrier types. The full language's definite descriptions are outside the displayed
fragment. Source: A. Artale, R. Kontchakov, A. Mazzullo and F. Wolter, *Non-rigid designators
in modal and temporal free description logics*, KR 2024, pp. 82–93,
doi:10.24963/kr.2024/8; arXiv:2405.07656v2, Preliminaries. -/
public def_wanted modalFreeSemantics (n : ℕ) : ModalFreeSemantics.{u, v} n

end Cslib.Logic.ModalFreeDescriptionWanted
