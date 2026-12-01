/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Epistemic.Translation

/-!
# Quantified public announcements

Arbitrary, group, and coalition announcement logics extend epistemic logic with public
announcements and one corresponding quantifier. The formulas quantified over are purely
epistemic: no public announcements or common knowledge. A group announcement conjoins one
knowledge statement from each group member. A coalition announcement requires a truthful
response from the complement whenever the coalition's own announcement is true.

We reuse `Cslib.Epistemic.Model` and interpret formulas on restrictions of its world type.
Satisfiability and validity range over S5 models. The finite-agent setting of the papers
is obtained by taking `Agent` finite.

See [Ågotnes, van Ditmarsch, and French, §2][qpal] for the languages and
[Galimullin and Kuijer, Definition 2.3][coalition] for the coalition truth condition.

[qpal]: https://arxiv.org/abs/2405.15671v2
[coalition]: https://arxiv.org/abs/2307.05060v1
-/

@[expose] public section

namespace Cslib.Epistemic.QuantifiedAnnouncements

universe u v

variable {World Atom Agent : Type*}

/-- The purely epistemic language, used for the announcements over which the operators quantify. -/
abbrev StaticFormula (Atom Agent : Type*) := {φ : Epistemic.Formula Atom Agent // φ.AnnCommonFree}

/-- A group announcement specifies one purely epistemic formula for each member to announce
as something they know. -/
abbrev Profile (Atom Agent : Type*) (G : Set Agent) :=
  {a : Agent // a ∈ G} → StaticFormula Atom Agent

/-- A group announcement holds when each member knows the formula they announce, in the
model restricted to the current world predicate `D`. -/
def Profile.Holds {G : Set Agent} (ρ : Profile Atom Agent G) (M : Model World Atom Agent)
    (D : World → Prop) (w : World) : Prop :=
  ∀ a : {a : Agent // a ∈ G}, SatAt M D (.know a.val (ρ a).val) w

/-- The choice of quantified announcement operator allowed in a language. -/
inductive Kind where
  | arbitrary
  | group
  | coalition

/-- Formulas extend the purely epistemic language with announcements and the one quantified
operator indicated by `kind`. Boolean and knowledge operators may apply to extended formulas. -/
inductive Formula (Atom Agent : Type*) (kind : Kind) where
  | static (φ : StaticFormula Atom Agent) : Formula Atom Agent kind
  | neg (φ : Formula Atom Agent kind) : Formula Atom Agent kind
  | and (φ ψ : Formula Atom Agent kind) : Formula Atom Agent kind
  | know (a : Agent) (φ : Formula Atom Agent kind) : Formula Atom Agent kind
  | announce (ψ φ : Formula Atom Agent kind) : Formula Atom Agent kind
  | arbitrary (enabled : kind = .arbitrary) (φ : Formula Atom Agent kind) : Formula Atom Agent kind
  | group (enabled : kind = .group) (G : Set Agent) (φ : Formula Atom Agent kind) :
      Formula Atom Agent kind
  | coalition (enabled : kind = .coalition) (G : Set Agent) (φ : Formula Atom Agent kind) :
      Formula Atom Agent kind

/-- Arbitrary public announcement logic. -/
abbrev APAL (Atom Agent : Type*) := Formula Atom Agent .arbitrary

/-- Group announcement logic. -/
abbrev GAL (Atom Agent : Type*) := Formula Atom Agent .group

/-- Coalition announcement logic. -/
abbrev CAL (Atom Agent : Type*) := Formula Atom Agent .coalition

variable {kind : Kind}

/-- Satisfaction at `w` in the restriction of `M` to worlds satisfying `D`. Callers evaluate
at worlds in `D`. Announcement guards are evaluated before restricting to their truth sets.
The arbitrary operator tests all true purely epistemic announcements, and the group operator
tests all true knowledge profiles of the group. For each truthful coalition challenge, a
complementary profile must hold at `w` and the postcondition must hold after both announcements. -/
def Formula.RealizeAt (M : Model World Atom Agent) :
    Formula Atom Agent kind → (World → Prop) → World → Prop
  | .static φ, D, w => SatAt M D φ.val w
  | .neg φ, D, w => ¬ RealizeAt M φ D w
  | .and φ ψ, D, w => RealizeAt M φ D w ∧ RealizeAt M ψ D w
  | .know a φ, D, w => ∀ v, D v → M.rel a w v → RealizeAt M φ D v
  | .announce ψ φ, D, w =>
      RealizeAt M ψ D w → RealizeAt M φ (fun v ↦ D v ∧ RealizeAt M ψ D v) w
  | .arbitrary _ φ, D, w =>
      ∀ ψ : StaticFormula Atom Agent, SatAt M D ψ.val w →
        RealizeAt M φ (fun v ↦ D v ∧ SatAt M D ψ.val v) w
  | .group _ G φ, D, w =>
      ∀ ρ : Profile Atom Agent G, ρ.Holds M D w →
        RealizeAt M φ (fun v ↦ D v ∧ ρ.Holds M D v) w
  | .coalition _ G φ, D, w =>
      ∀ ρ : Profile Atom Agent G, ∃ σ : Profile Atom Agent {a | a ∉ G},
        ρ.Holds M D w →
          σ.Holds M D w ∧ RealizeAt M φ (fun v ↦ D v ∧ ρ.Holds M D v ∧ σ.Holds M D v) w

/-- Satisfaction at a world of the original, unrestricted epistemic model. -/
def Formula.Realize (φ : Formula Atom Agent kind) (M : Model World Atom Agent) (w : World) : Prop :=
  φ.RealizeAt M (fun _ ↦ True) w

/-- An epistemic model is S5 when every agent's accessibility relation is an equivalence. -/
def IsS5 (M : Model World Atom Agent) : Prop :=
  ∀ a, Equivalence (M.rel a)

/-- A formula is satisfiable if it holds at a world of an S5 model. We take the carrier in
the maximum of the atom and agent universes. -/
def Satisfiable {Atom : Type u} {Agent : Type v} (φ : Formula Atom Agent kind) : Prop :=
  ∃ (V : Type (max u v)) (M : Model V Atom Agent), IsS5 M ∧ ∃ w : V, φ.Realize M w

/-- A formula is valid if it holds at every world in every S5 model whose carrier is in the
maximum of the atom and agent universes. -/
def Valid {Atom : Type u} {Agent : Type v} (φ : Formula Atom Agent kind) : Prop :=
  ∀ (V : Type (max u v)) (M : Model V Atom Agent), IsS5 M → ∀ w : V, φ.Realize M w

end Cslib.Epistemic.QuantifiedAnnouncements
