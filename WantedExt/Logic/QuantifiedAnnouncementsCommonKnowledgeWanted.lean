/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Epistemic.QuantifiedAnnouncements
public import Mathlib.Basic.Countable.Defs

/-!
# Quantified public announcement logics with common knowledge

APALC, GALC and CALC quantify announcements over the existing PALC language,
including public announcements and common knowledge. The Boolean basis of
PALC is the implication and falsity basis of `Cslib.Epistemic.Formula`.
-/

@[expose] public section

namespace Cslib.Logic.QuantifiedAnnouncementsCommonKnowledgeWanted

open Cslib.Epistemic (Model SatAt groupRel)
open Cslib.Epistemic.QuantifiedAnnouncements (Kind)

universe u v

/-- Public announcement logic with common knowledge, without quantified announcements. -/
abbrev PALC (Atom : Type u) (Agent : Type v) := Cslib.Epistemic.Formula Atom Agent

/-- APALC, GALC and CALC syntax, with the quantified operator selected by `kind`.
The `palc` constructor embeds the entire unquantified language, including atoms. -/
inductive Formula (Atom : Type u) (Agent : Type v) (kind : Kind) where
  | palc (φ : PALC Atom Agent) : Formula Atom Agent kind
  | neg (φ : Formula Atom Agent kind) : Formula Atom Agent kind
  | and (φ ψ : Formula Atom Agent kind) : Formula Atom Agent kind
  | know (a : Agent) (φ : Formula Atom Agent kind) : Formula Atom Agent kind
  | common (G : Set Agent) (φ : Formula Atom Agent kind) : Formula Atom Agent kind
  | announce (ψ φ : Formula Atom Agent kind) : Formula Atom Agent kind
  | arbitrary (enabled : kind = .arbitrary) (φ : Formula Atom Agent kind) :
      Formula Atom Agent kind
  | group (enabled : kind = .group) (G : Set Agent) (φ : Formula Atom Agent kind) :
      Formula Atom Agent kind
  | coalition (enabled : kind = .coalition) (G : Set Agent) (φ : Formula Atom Agent kind) :
      Formula Atom Agent kind

/-- Arbitrary public announcement logic with common knowledge. -/
abbrev APALC (Atom : Type u) (Agent : Type v) := Formula Atom Agent .arbitrary

/-- Group announcement logic with common knowledge. -/
abbrev GALC (Atom : Type u) (Agent : Type v) := Formula Atom Agent .group

/-- Coalition announcement logic with common knowledge. -/
abbrev CALC (Atom : Type u) (Agent : Type v) := Formula Atom Agent .coalition

/-- Erase the embedding and derived Booleans on precisely the fragment without quantifiers. -/
def Formula.toPALC {Atom : Type u} {Agent : Type v} {kind : Kind} :
    Formula Atom Agent kind → Option (PALC Atom Agent)
  | .palc φ => some φ
  | .neg φ => φ.toPALC.map Cslib.Epistemic.Formula.not
  | .and φ ψ => do
      let φ' ← φ.toPALC
      let ψ' ← ψ.toPALC
      pure (Cslib.Epistemic.Formula.and φ' ψ')
  | .know a φ => φ.toPALC.map (.know a)
  | .common G φ => φ.toPALC.map (.common G)
  | .announce ψ φ => do
      let ψ' ← ψ.toPALC
      let φ' ← φ.toPALC
      pure (.announce ψ' φ')
  | .arbitrary _ _ | .group _ _ _ | .coalition _ _ _ => none

/-- One PALC formula for each member of a group. -/
abbrev Profile (Atom : Type u) (Agent : Type v) (G : Set Agent) :=
  {a : Agent // a ∈ G} → PALC Atom Agent

/-- The conjunction of the members' knowledge of their announced PALC formulas. -/
def Profile.Holds {World : Type*} {Atom : Type u} {Agent : Type v} {G : Set Agent}
    (ρ : Profile Atom Agent G) (M : Model World Atom Agent) (D : World → Prop)
    (s : World) : Prop :=
  ∀ a : {a : Agent // a ∈ G}, SatAt M D (.know a.val (ρ a)) s

/-- The two equivalence-relation interfaces describe the same S5 models. -/
theorem isS5_iff_isEquiv {World : Type*} {Atom : Type u} {Agent : Type v}
    (M : Model World Atom Agent) : M.IsS5 ↔ ∀ a, IsEquiv World (M.rel a) := by
  exact forall_congr' (fun a => equivalence_iff_isEquiv (M.rel a))

/-- Satisfaction on restrictions and satisfiability for finite agents and countable atoms.
World carriers have no finiteness or countability condition; their universe follows the
existing quantified-announcement satisfiability predicate. -/
structure AnnouncementSemantics (Atom : Type u) (Agent : Type v)
    [Countable Atom] [Finite Agent] where
  satisfies : {World : Type (max u v)} → {kind : Kind} → Model World Atom Agent →
    (World → Prop) → World → Formula Atom Agent kind → Prop
  satisfiable : {kind : Kind} → Formula Atom Agent kind → Prop
  palc_agrees : ∀ {World : Type (max u v)} {kind : Kind}
    (M : Model World Atom Agent) (D : World → Prop) (s : World) (ψ : PALC Atom Agent),
    satisfies (kind := kind) M D s (.palc ψ) ↔ SatAt M D ψ s
  neg_spec : ∀ {World : Type (max u v)} {kind : Kind}
    (M : Model World Atom Agent) (D : World → Prop) (s : World) (φ : Formula Atom Agent kind),
    satisfies M D s (.neg φ) ↔ ¬ satisfies M D s φ
  and_spec : ∀ {World : Type (max u v)} {kind : Kind}
    (M : Model World Atom Agent) (D : World → Prop) (s : World)
    (φ ψ : Formula Atom Agent kind),
    satisfies M D s (.and φ ψ) ↔ satisfies M D s φ ∧ satisfies M D s ψ
  know_spec : ∀ {World : Type (max u v)} {kind : Kind}
    (M : Model World Atom Agent) (D : World → Prop) (s : World) (a : Agent)
    (φ : Formula Atom Agent kind),
    satisfies M D s (.know a φ) ↔ ∀ t, D t → M.rel a s t → satisfies M D t φ
  common_spec : ∀ {World : Type (max u v)} {kind : Kind}
    (M : Model World Atom Agent) (D : World → Prop) (s : World) (G : Set Agent)
    (φ : Formula Atom Agent kind),
    satisfies M D s (.common G φ) ↔
      ∀ t, Relation.ReflTransGen (fun x y => D y ∧ groupRel M G x y) s t →
        satisfies M D t φ
  announce_spec : ∀ {World : Type (max u v)} {kind : Kind}
    (M : Model World Atom Agent) (D : World → Prop) (s : World)
    (ψ φ : Formula Atom Agent kind),
    satisfies M D s (.announce ψ φ) ↔
      (satisfies M D s ψ → satisfies M (fun t => D t ∧ satisfies M D t ψ) s φ)
  arbitrary_spec : ∀ {World : Type (max u v)} (M : Model World Atom Agent)
    (D : World → Prop) (s : World) (φ : APALC Atom Agent),
    satisfies M D s (.arbitrary rfl φ) ↔
      ∀ ψ : PALC Atom Agent, SatAt M D ψ s →
        satisfies M (fun t => D t ∧ SatAt M D ψ t) s φ
  group_spec : ∀ {World : Type (max u v)} (M : Model World Atom Agent)
    (D : World → Prop) (s : World) (G : Set Agent) (φ : GALC Atom Agent),
    satisfies M D s (.group rfl G φ) ↔
      ∀ ρ : Profile Atom Agent G, ρ.Holds M D s →
        satisfies M (fun t => D t ∧ ρ.Holds M D t) s φ
  coalition_spec : ∀ {World : Type (max u v)} (M : Model World Atom Agent)
    (D : World → Prop) (s : World) (G : Set Agent) (φ : CALC Atom Agent),
    satisfies M D s (.coalition rfl G φ) ↔
      ∀ ρ : Profile Atom Agent G, ∃ σ : Profile Atom Agent {a | a ∉ G},
        ρ.Holds M D s → σ.Holds M D s ∧
          satisfies M (fun t => D t ∧ ρ.Holds M D t ∧ σ.Holds M D t) s φ
  palc_fragment : ∀ {World : Type (max u v)} {kind : Kind}
    (M : Model World Atom Agent) (D : World → Prop) (s : World)
    (φ : Formula Atom Agent kind) (ψ : PALC Atom Agent),
    φ.toPALC = some ψ → (satisfies M D s φ ↔ SatAt M D ψ s)
  empty_profile : ∀ {World : Type (max u v)} (M : Model World Atom Agent)
    (D : World → Prop) (s : World) (ρ : Profile Atom Agent ∅), ρ.Holds M D s
  empty_reach : ∀ {World : Type (max u v)} (M : Model World Atom Agent)
    (D : World → Prop) (s t : World),
    Relation.ReflTransGen (fun x y => D y ∧ groupRel M ∅ x y) s t ↔ s = t
  satisfiable_spec : ∀ {kind : Kind} (φ : Formula Atom Agent kind),
    satisfiable φ ↔ ∃ (World : Type (max u v)) (M : Model World Atom Agent),
      (∀ a, IsEquiv World (M.rel a)) ∧ ∃ s : World, satisfies M (fun _ => True) s φ

/-- **Quantified public announcement logics with common knowledge.** For finite agents and
countable propositional variables, APALC, GALC and CALC extend PALC by the arbitrary, group and
coalition announcement operators, respectively. PALC is exactly the fragment without quantified
announcements, using the existing implication and falsity Boolean basis. Models have nonempty
worlds, valuations and equivalence relations for individual knowledge; group common knowledge
uses reflexive-transitive reachability. Public announcements restrict the current model.
All quantified announcements range over PALC, including announcements and common knowledge;
group profiles conjoin individual knowledge, and each coalition challenge admits a truthful
complementary response whenever the challenge is true. Empty profiles are tautologies and
empty-group reachability is identity. Satisfiability is truth at a world of an S5 model.

Source: R. Galimullin and L. B. Kuijer, "Satisfiability of arbitrary public announcement logic
with common knowledge is Σ¹₁-hard", TARK 2023, EPTCS 379, pp. 260–271,
https://doi.org/10.4204/EPTCS.379.21; read as https://arxiv.org/abs/2307.05060v1,
Section 2, Definitions 2.1–2.3 and Remark 1. -/
public def_wanted announcementSemantics (Atom : Type u) (Agent : Type v)
    [Countable Atom] [Finite Agent] : AnnouncementSemantics Atom Agent

end Cslib.Logic.QuantifiedAnnouncementsCommonKnowledgeWanted
