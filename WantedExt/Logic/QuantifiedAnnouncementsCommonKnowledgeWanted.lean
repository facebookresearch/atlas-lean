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

/-- The formulas of APALC, GALC and CALC, given by the grammar
`φ ::= ψ | ¬φ | φ ∧ φ | K_a φ | C_G φ | [φ]φ | Q φ`, where `ψ` ranges over the formulas of PALC
(public announcement logic with common knowledge, atoms included), `a` over agents, `G` over
groups of agents, and the quantifier `Q` is `[!]` for APALC, `[G]` for a group `G` in GALC and
`[⟨G⟩]` for a group `G` in CALC; each language has only its own quantifier. -/
inductive Formula (Atom : Type u) (Agent : Type v) (kind : Kind) where
  | palc (φ : Cslib.Epistemic.Formula Atom Agent) : Formula Atom Agent kind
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

/-- APALC, arbitrary public announcement logic with common knowledge: the formulas above with
the arbitrary announcement quantifier `[!]` as the only quantifier. -/
abbrev APALC (Atom : Type u) (Agent : Type v) := Formula Atom Agent .arbitrary

/-- GALC, group announcement logic with common knowledge: the formulas above with the group
announcement quantifiers `[G]` as the only quantifiers. -/
abbrev GALC (Atom : Type u) (Agent : Type v) := Formula Atom Agent .group

/-- CALC, coalition announcement logic with common knowledge: the formulas above with the
coalition announcement quantifiers `[⟨G⟩]` as the only quantifiers. -/
abbrev CALC (Atom : Type u) (Agent : Type v) := Formula Atom Agent .coalition

/-- The translation of a quantifier-free formula into PALC: an embedded PALC formula maps to
itself, negation to implication into falsity, and conjunction, knowledge, common knowledge and
announcement to the same connectives of PALC; it is undefined on any formula in which a
quantifier occurs. -/
def Formula.toPALC {Atom : Type u} {Agent : Type v} {kind : Kind} :
    Formula Atom Agent kind → Option (Cslib.Epistemic.Formula Atom Agent)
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

/-- **PALC announcement profile.** For a group `G` of agents, a choice of one PALC formula for
each member of `G`. -/
abbrev Profile (Atom : Type u) (Agent : Type v) (G : Set Agent) :=
  {a : Agent // a ∈ G} → Cslib.Epistemic.Formula Atom Agent

/-- A profile holds at a world `s` of the model restricted to the worlds satisfying `D` when every
member `a` of the group knows its formula `ρ(a)` at `s` in that restricted model. -/
def Profile.Holds {World : Type*} {Atom : Type u} {Agent : Type v} {G : Set Agent}
    (ρ : Profile Atom Agent G) (M : Model World Atom Agent) (D : World → Prop)
    (s : World) : Prop :=
  ∀ a : {a : Agent // a ∈ G}, SatAt M D (.know a.val (ρ a)) s

/-- A model is S5 if and only if every agent's accessibility relation is an equivalence
relation. -/
theorem isS5_iff_isEquiv {World : Type*} {Atom : Type u} {Agent : Type v}
    (M : Model World Atom Agent) : M.IsS5 ↔ ∀ a, IsEquiv World (M.rel a) := by
  exact forall_congr' (fun a => equivalence_iff_isEquiv (M.rel a))

/-- A semantics for APALC, GALC and CALC, for finite agents and countable atoms: a satisfaction
relation `M, D, s ⊨ φ` in the model `M` restricted to the worlds satisfying `D`, and a
satisfiability predicate, subject to the truth clauses of Galimullin and Kuijer (2023,
Definition 2.3). An embedded PALC formula is true as in PALC; negation and conjunction are
classical; `K_a φ` holds at `s` when `φ` holds at every world of the restriction that `a`
cannot distinguish from `s`; `C_G φ` holds when `φ` holds at every world reachable from `s` in
the restriction by steps of members of `G`; `[ψ]φ` holds when, if `ψ` holds at `s`, `φ` holds at
`s` in the restriction to the worlds satisfying `ψ`; `[!]φ` holds when `φ` holds after every true
announcement of a PALC formula; `[G]φ` holds when `φ` holds after every true joint announcement
of a profile of `G`; and `[⟨G⟩]φ` holds when for every profile of `G` there is a profile of the
other agents such that, if the first holds, the second holds and `φ` holds after both are
announced. Formulas of PALC keep their PALC truth values, empty profiles always hold, and
reachability by the empty group is identity. A formula is satisfiable when it is true at some
world of some model whose accessibility relations are equivalence relations; worlds range over
one universe, as in the existing satisfiability predicate for quantified announcements. -/
structure AnnouncementSemantics (Atom : Type u) (Agent : Type v)
    [Countable Atom] [Finite Agent] where
  satisfies : {World : Type (max u v)} → {kind : Kind} → Model World Atom Agent →
    (World → Prop) → World → Formula Atom Agent kind → Prop
  satisfiable : {kind : Kind} → Formula Atom Agent kind → Prop
  palc_agrees : ∀ {World : Type (max u v)} {kind : Kind}
    (M : Model World Atom Agent) (D : World → Prop) (s : World)
    (ψ : Cslib.Epistemic.Formula Atom Agent),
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
      ∀ ψ : Cslib.Epistemic.Formula Atom Agent, SatAt M D ψ s →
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
    (φ : Formula Atom Agent kind) (ψ : Cslib.Epistemic.Formula Atom Agent),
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
