/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Epistemic.QuantifiedAnnouncementsCommonKnowledge
import Mathlib.Data.Set.Basic

/-!
# The semantics of quantified public announcement logics with common knowledge

This module constructs a semantics of APALC, GALC and CALC (`announcementSemantics`), the
satisfaction relation of Galimullin and Kuijer, together with every clause that the
specification `AnnouncementSemantics` asks of it.

## Main definitions

* `announcementSemantics`: the semantics of APALC, GALC and CALC.

## Implementation notes

Satisfaction `M, D, s ⊨ φ`, in the model `M` restricted to the worlds satisfying `D`, is defined
by structural recursion on `φ`, with `D` and `s` varying. An embedded PALC formula is evaluated by
`Cslib.Epistemic.SatAt`; the knowledge and common knowledge clauses quantify over the worlds of
the restriction, and an announcement `[ψ]φ` evaluates `φ` in the restriction to the worlds
satisfying `ψ`. The quantifiers range over PALC formulas, which `Cslib.Epistemic.SatAt`
evaluates, so the recursion stays structural: `[!]φ` restricts to the truth set of a PALC formula,
`[G]φ` to the worlds where every member of `G` knows its formula of a profile, and `[⟨G⟩]φ` asks,
for every profile of `G`, for a profile of the other agents that holds whenever the first does,
after which `φ` holds in the restriction to the worlds where both hold. Each truth clause of the
specification then holds by definition.

On a formula without quantifiers, the satisfaction relation agrees with
`Cslib.Epistemic.SatAt` on its translation into PALC, by induction on the formula: the
conjunction of PALC is encoded with implication and falsity, which is classical conjunction, and
the steps of common knowledge in `Cslib.Epistemic.SatAt` are those of `groupRel` into the
restriction, written with the existential quantifier outside. Reachability by the empty group
is identity, since no member takes a step, and the profiles of the empty group hold vacuously.
Satisfiability is truth at a world of a model whose accessibility relations are equivalence
relations.

## References

* R. Galimullin and L. B. Kuijer, "Satisfiability of arbitrary public announcement logic with
  common knowledge is Σ¹₁-hard", TARK 2023, EPTCS 379, pp. 260–271,
  <https://doi.org/10.4204/EPTCS.379.21>; numbering of arXiv:2307.05060v1 (the version read):
  Section 2, Definitions 2.1–2.3 and Remark 1.
-/

public section

namespace Cslib.Logic.QuantifiedAnnouncementsCommonKnowledgeWanted

open Cslib.Epistemic (Model SatAt groupRel)
open Cslib.Epistemic.QuantifiedAnnouncements (Kind)

universe u v

-- Satisfaction at `s` in the restriction of `M` to the worlds satisfying `D`, by recursion on the
-- formula.
private def realizeAt {World : Type*} {Atom : Type u} {Agent : Type v} {kind : Kind}
    (M : Model World Atom Agent) : Formula Atom Agent kind → (World → Prop) → World → Prop
  | .palc ψ, D, s => SatAt M D ψ s
  | .neg φ, D, s => ¬ realizeAt M φ D s
  | .and φ ψ, D, s => realizeAt M φ D s ∧ realizeAt M ψ D s
  | .know a φ, D, s => ∀ t, D t → M.rel a s t → realizeAt M φ D t
  | .common G φ, D, s =>
      ∀ t, Relation.ReflTransGen (fun x y => D y ∧ groupRel M G x y) s t → realizeAt M φ D t
  | .announce ψ φ, D, s =>
      realizeAt M ψ D s → realizeAt M φ (fun t => D t ∧ realizeAt M ψ D t) s
  | .arbitrary _ φ, D, s =>
      ∀ ψ : Cslib.Epistemic.Formula Atom Agent, SatAt M D ψ s →
        realizeAt M φ (fun t => D t ∧ SatAt M D ψ t) s
  | .group _ G φ, D, s =>
      ∀ ρ : Profile Atom Agent G, ρ.Holds M D s →
        realizeAt M φ (fun t => D t ∧ ρ.Holds M D t) s
  | .coalition _ G φ, D, s =>
      ∀ ρ : Profile Atom Agent G, ∃ σ : Profile Atom Agent {a | a ∉ G},
        ρ.Holds M D s → σ.Holds M D s ∧
          realizeAt M φ (fun t => D t ∧ ρ.Holds M D t ∧ σ.Holds M D t) s

-- On a formula without quantifiers, satisfaction agrees with PALC satisfaction of its
-- translation.
private theorem realizeAt_iff_satAt_of_toPALC {World : Type*} {Atom : Type u} {Agent : Type v}
    {kind : Kind} (M : Model World Atom Agent) :
    ∀ (φ : Formula Atom Agent kind) (ψ : Cslib.Epistemic.Formula Atom Agent) (D : World → Prop)
      (s : World), φ.toPALC = some ψ → (realizeAt M φ D s ↔ SatAt M D ψ s) := by
  intro φ
  induction φ with
  | palc ψ₀ =>
    intro ψ D s h
    simp only [Formula.toPALC, Option.some.injEq] at h
    subst h
    rfl
  | neg φ ih =>
    intro ψ D s h
    simp only [Formula.toPALC, Option.map_eq_some_iff] at h
    obtain ⟨ψ₁, h₁, rfl⟩ := h
    exact not_congr (ih ψ₁ D s h₁)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ψ D s h
    simp only [Formula.toPALC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ψ₁, h₁, ψ₂, h₂, rfl⟩ := h
    change (realizeAt M φ₁ D s ∧ realizeAt M φ₂ D s) ↔
      ¬ (SatAt M D ψ₁ s → SatAt M D ψ₂ s → False)
    rw [ih₁ ψ₁ D s h₁, ih₂ ψ₂ D s h₂]
    exact ⟨fun h f => f h.1 h.2, fun h => ⟨Classical.byContradiction fun h₁ => h fun a _ => h₁ a,
      Classical.byContradiction fun h₂ => h fun _ b => h₂ b⟩⟩
  | know a φ ih =>
    intro ψ D s h
    simp only [Formula.toPALC, Option.map_eq_some_iff] at h
    obtain ⟨ψ₁, h₁, rfl⟩ := h
    exact forall_congr' fun t => imp_congr_right fun _ => imp_congr_right fun _ => ih ψ₁ D t h₁
  | common G φ ih =>
    intro ψ D s h
    simp only [Formula.toPALC, Option.map_eq_some_iff] at h
    obtain ⟨ψ₁, h₁, rfl⟩ := h
    have hrel : (fun x y => D y ∧ groupRel M G x y) = fun x y => ∃ i ∈ G, D y ∧ M.rel i x y := by
      funext x y
      simp only [groupRel, eq_iff_iff]
      constructor
      · rintro ⟨hy, i, hi, hxy⟩
        exact ⟨i, hi, hy, hxy⟩
      · rintro ⟨i, hi, hy, hxy⟩
        exact ⟨hy, i, hi, hxy⟩
    change (∀ t, Relation.ReflTransGen (fun x y => D y ∧ groupRel M G x y) s t →
        realizeAt M φ D t) ↔
      ∀ t, Relation.ReflTransGen (fun x y => ∃ i ∈ G, D y ∧ M.rel i x y) s t → SatAt M D ψ₁ t
    rw [hrel]
    exact forall_congr' fun t => imp_congr_right fun _ => ih ψ₁ D t h₁
  | announce φ₁ φ₂ ih₁ ih₂ =>
    intro ψ D s h
    simp only [Formula.toPALC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ψ₁, h₁, ψ₂, h₂, rfl⟩ := h
    have hdom : (fun t => D t ∧ realizeAt M φ₁ D t) = fun t => D t ∧ SatAt M D ψ₁ t := by
      funext t
      rw [ih₁ ψ₁ D t h₁]
    change (realizeAt M φ₁ D s → realizeAt M φ₂ (fun t => D t ∧ realizeAt M φ₁ D t) s) ↔
      (SatAt M D ψ₁ s → SatAt M (fun t => D t ∧ SatAt M D ψ₁ t) ψ₂ s)
    rw [hdom]
    exact imp_congr (ih₁ ψ₁ D s h₁) (ih₂ ψ₂ _ s h₂)
  | arbitrary _ φ _ =>
    intro ψ D s h
    simp [Formula.toPALC] at h
  | group _ G φ _ =>
    intro ψ D s h
    simp [Formula.toPALC] at h
  | coalition _ G φ _ =>
    intro ψ D s h
    simp [Formula.toPALC] at h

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
def announcementSemantics (Atom : Type u) (Agent : Type v)
    [Countable Atom] [Finite Agent] : AnnouncementSemantics Atom Agent where
  satisfies M D s φ := realizeAt M φ D s
  satisfiable φ := ∃ (World : Type (max u v)) (M : Model World Atom Agent),
    (∀ a, IsEquiv World (M.rel a)) ∧ ∃ s : World, realizeAt M φ (fun _ => True) s
  palc_agrees _ _ _ _ := Iff.rfl
  neg_spec _ _ _ _ := Iff.rfl
  and_spec _ _ _ _ _ := Iff.rfl
  know_spec _ _ _ _ _ := Iff.rfl
  common_spec _ _ _ _ _ := Iff.rfl
  announce_spec _ _ _ _ _ := Iff.rfl
  arbitrary_spec _ _ _ _ := Iff.rfl
  group_spec _ _ _ _ _ := Iff.rfl
  coalition_spec _ _ _ _ _ := Iff.rfl
  palc_fragment M D s φ ψ h := realizeAt_iff_satAt_of_toPALC M φ ψ D s h
  empty_profile _ _ _ _ a := absurd a.2 (Set.notMem_empty _)
  empty_reach M D s t := by
    rw [Relation.reflTransGen_iff_eq fun _ ⟨_, _, hi, _⟩ => Set.notMem_empty _ hi, eq_comm]
  satisfiable_spec _ := Iff.rfl

end Cslib.Logic.QuantifiedAnnouncementsCommonKnowledgeWanted
