/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Epistemic.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace Cslib.Epistemic.QuantifiedAnnouncement

universe u v w

/-- The announcement-free epistemic fragment, using the existing formula encodings. -/
inductive IsEpistemic {Atom : Type v} {Agent : Type w} : Formula Atom Agent → Prop where
  | atom (p : Atom) : IsEpistemic (.atom p)
  | neg {φ : Formula Atom Agent} (hφ : IsEpistemic φ) : IsEpistemic (.not φ)
  | conj {φ ψ : Formula Atom Agent} (hφ : IsEpistemic φ) (hψ : IsEpistemic ψ) :
      IsEpistemic (.and φ ψ)
  | know (a : Agent) {φ : Formula Atom Agent} (hφ : IsEpistemic φ) :
      IsEpistemic (.know a φ)

/-- A finite conjunction of knowledge announcements, with truth as the empty conjunction. -/
def IsGroupAnnouncement {Atom : Type v} {Agent : Type w} (G : Set Agent)
    (ψ : Formula Atom Agent) : Prop :=
  ∃ (agents : List Agent) (contents : Agent → Formula Atom Agent),
    agents.Nodup ∧ (∀ a, a ∈ agents ↔ a ∈ G) ∧
    (∀ a ∈ G, IsEpistemic (contents a)) ∧
    ψ = agents.foldr (fun a rest => .and (.know a (contents a)) rest) (.imp .bot .bot)

/-- The three quantified announcement languages. -/
inductive Logic where
  | apal
  | gal
  | cal

/-- Each language has its own quantified operator and public announcements of extended formulas. -/
inductive AnnouncementFormula (Atom : Type v) (Agent : Type w) : Logic → Type (max v w) where
  | epistemic {L : Logic} (φ : Formula Atom Agent) (hφ : IsEpistemic φ) :
      AnnouncementFormula Atom Agent L
  | neg {L : Logic} (φ : AnnouncementFormula Atom Agent L) :
      AnnouncementFormula Atom Agent L
  | conj {L : Logic} (φ ψ : AnnouncementFormula Atom Agent L) :
      AnnouncementFormula Atom Agent L
  | know {L : Logic} (a : Agent) (φ : AnnouncementFormula Atom Agent L) :
      AnnouncementFormula Atom Agent L
  | announce {L : Logic} (ψ φ : AnnouncementFormula Atom Agent L) :
      AnnouncementFormula Atom Agent L
  | arbitrary (φ : AnnouncementFormula Atom Agent .apal) :
      AnnouncementFormula Atom Agent .apal
  | group (G : Set Agent) (φ : AnnouncementFormula Atom Agent .gal) :
      AnnouncementFormula Atom Agent .gal
  | coalition (G : Set Agent) (φ : AnnouncementFormula Atom Agent .cal) :
      AnnouncementFormula Atom Agent .cal

/-- The existing nonempty epistemic models, with equivalence relations for every agent. -/
abbrev S5Model (World : Type u) (Atom : Type v) (Agent : Type w) :=
  {M : Model World Atom Agent // M.IsS5}

/-- Satisfaction in current submodels and satisfiability for APAL, GAL and CAL. -/
structure Semantics (Atom : Type v) (Agent : Type w) where
  satAt : {World : Type u} → S5Model World Atom Agent → (World → Prop) →
    {L : Logic} → AnnouncementFormula Atom Agent L → World → Prop
  epistemic : ∀ {World : Type u} (M : S5Model World Atom Agent) (P : World → Prop)
    {L : Logic} (φ : Formula Atom Agent) (hφ : IsEpistemic φ) (s : World),
    satAt M P (AnnouncementFormula.epistemic (L := L) φ hφ) s ↔ SatAt M.val P φ s
  neg : ∀ {World : Type u} (M : S5Model World Atom Agent) (P : World → Prop)
    {L : Logic} (φ : AnnouncementFormula Atom Agent L) (s : World),
    satAt M P (.neg φ) s ↔ ¬ satAt M P φ s
  conj : ∀ {World : Type u} (M : S5Model World Atom Agent) (P : World → Prop)
    {L : Logic} (φ ψ : AnnouncementFormula Atom Agent L) (s : World),
    satAt M P (.conj φ ψ) s ↔ satAt M P φ s ∧ satAt M P ψ s
  know : ∀ {World : Type u} (M : S5Model World Atom Agent) (P : World → Prop)
    {L : Logic} (a : Agent) (φ : AnnouncementFormula Atom Agent L) (s : World),
    satAt M P (.know a φ) s ↔
      ∀ t, P t → M.val.rel a s t → satAt M P φ t
  announce : ∀ {World : Type u} (M : S5Model World Atom Agent) (P : World → Prop)
    {L : Logic} (ψ φ : AnnouncementFormula Atom Agent L) (s : World),
    satAt M P (.announce ψ φ) s ↔
      (satAt M P ψ s → satAt M (fun t => P t ∧ satAt M P ψ t) φ s)
  arbitrary : ∀ {World : Type u} (M : S5Model World Atom Agent) (P : World → Prop)
    (φ : AnnouncementFormula Atom Agent .apal) (s : World),
    satAt M P (.arbitrary φ) s ↔
      ∀ ψ : Formula Atom Agent, IsEpistemic ψ →
        (SatAt M.val P ψ s → satAt M (fun t => P t ∧ SatAt M.val P ψ t) φ s)
  group : ∀ {World : Type u} (M : S5Model World Atom Agent) (P : World → Prop)
    (G : Set Agent) (φ : AnnouncementFormula Atom Agent .gal) (s : World),
    satAt M P (.group G φ) s ↔
      ∀ ψ : Formula Atom Agent, IsGroupAnnouncement G ψ →
        (SatAt M.val P ψ s → satAt M (fun t => P t ∧ SatAt M.val P ψ t) φ s)
  coalition : ∀ {World : Type u} (M : S5Model World Atom Agent) (P : World → Prop)
    (G : Set Agent) (φ : AnnouncementFormula Atom Agent .cal) (s : World),
    satAt M P (.coalition G φ) s ↔
      ∀ ψ : Formula Atom Agent, IsGroupAnnouncement G ψ →
        ∃ ψ' : Formula Atom Agent, IsGroupAnnouncement {a | a ∉ G} ψ' ∧
          (SatAt M.val P ψ s → SatAt M.val P ψ' s ∧
            satAt M (fun t => P t ∧ SatAt M.val P ψ t ∧ SatAt M.val P ψ' t) φ s)
  satisfiable : {L : Logic} → AnnouncementFormula Atom Agent L → Prop
  satisfiable_iff : ∀ {L : Logic} (φ : AnnouncementFormula Atom Agent L),
    satisfiable φ ↔ ∃ (World : Type u) (M : S5Model World Atom Agent) (s : World),
      satAt M (fun _ => True) φ s

/-- **Arbitrary, group and coalition announcement logics.** For finite agents and countable
atoms, specify APAL, GAL and CAL over nonempty S5 epistemic models, with their respective
languages, current-submodel satisfaction, and satisfiability in some pointed model.
Quantified announcements use only EL; group announcements are conjunctions of what group
members know. Coalition announcements universally quantify a group's announcement and
existentially choose a complementary group's response, requiring a true simultaneous joint
announcement and truth of the continuation after it.

Sources: Ågotnes, van Ditmarsch and French, "The undecidability of quantified announcements",
Studia Logica 104 (2016), doi:10.1007/s11225-016-9657-0, corrected version
https://arxiv.org/abs/2405.15671v2, Section 2; Galimullin and Kuijer, "Satisfiability of arbitrary
public announcement logic with common knowledge is Σ¹₁-hard", EPTCS 379 (2023),
doi:10.4204/EPTCS.379.21, https://arxiv.org/abs/2307.05060v1, Definition 2.3.
The coalition clause uses the latter source's diamond, correcting the former source's box. -/
def_wanted announcementLogics (Atom : Type v) (Agent : Type w) [Finite Agent] [Countable Atom] :
    Semantics.{u, v, w} Atom Agent

end Cslib.Epistemic.QuantifiedAnnouncement
