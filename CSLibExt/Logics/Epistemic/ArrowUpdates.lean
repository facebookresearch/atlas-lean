/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Epistemic.Basic

/-!
# Arrow update logic

An arrow update restricts the accessibility relations of an epistemic model. An arrow is
retained when it already exists and some clause for its agent holds at both endpoints, each
tested in the old model. The carrier and valuation do not change.

The syntax distinguishes the languages with and without arbitrary updates. The arbitrary
modality ranges only over updates whose guards are in the latter language, so its semantics
can reuse the non-arbitrary evaluator. Common knowledge, when enabled, quantifies over paths
along the union of the agent relations, including paths of length zero.

See [van Ditmarsch, van der Hoek and Kuijer, §2][aaul] and [Kuijer, §2][aaulc].

[aaul]: https://arxiv.org/abs/1609.05686v1
[aaulc]: https://arxiv.org/abs/1707.08754v1
-/

@[expose] public section

namespace Cslib.Epistemic.ArrowUpdates

universe u v

mutual

/-- Arrow-update formulas. The two flags enable common knowledge and arbitrary updates,
respectively, including in guards of explicit updates. -/
inductive Formula (Atom : Type u) (Agent : Type v) (common arbitrary : Bool) where
  | atom (a : Atom) : Formula Atom Agent common arbitrary
  | bot : Formula Atom Agent common arbitrary
  | neg (φ : Formula Atom Agent common arbitrary) : Formula Atom Agent common arbitrary
  | and (φ ψ : Formula Atom Agent common arbitrary) : Formula Atom Agent common arbitrary
  | box (i : Agent) (φ : Formula Atom Agent common arbitrary) : Formula Atom Agent common arbitrary
  | commonKnowledge (enabled : common = true) (φ : Formula Atom Agent common arbitrary) :
      Formula Atom Agent common arbitrary
  | after (U : Update Atom Agent common arbitrary) (φ : Formula Atom Agent common arbitrary) :
      Formula Atom Agent common arbitrary
  | allUpdates (enabled : arbitrary = true) (φ : Formula Atom Agent common arbitrary) :
      Formula Atom Agent common arbitrary

/-- A nonempty finite list of clauses. Different orders and repetitions give the same
restriction, since an arrow needs only one matching clause. -/
inductive Update (Atom : Type u) (Agent : Type v) (common arbitrary : Bool) where
  | clause (source : Formula Atom Agent common arbitrary) (agent : Agent)
      (target : Formula Atom Agent common arbitrary) : Update Atom Agent common arbitrary
  | combine (U V : Update Atom Agent common arbitrary) : Update Atom Agent common arbitrary

end

variable {W Atom Agent : Type*} {common arbitrary : Bool}

/-- Arrow-update logic, without quantification over updates or common knowledge. -/
abbrev AUL (Atom Agent : Type*) := Formula Atom Agent false false

/-- Arbitrary arrow-update logic without common knowledge. -/
abbrev AAUL (Atom Agent : Type*) := Formula Atom Agent false true

/-- Non-arbitrary arrow-update logic with common knowledge. -/
abbrev AULC (Atom Agent : Type*) := Formula Atom Agent true false

/-- Arbitrary arrow-update logic with common knowledge. -/
abbrev AAULC (Atom Agent : Type*) := Formula Atom Agent true true

mutual

/-- Interpret a formula with an explicit accessibility relation `updateRelation` between
models, used only for the arbitrary-update modality. -/
def RealizeWith (updateRelation : Model W Atom Agent → Model W Atom Agent → Prop) :
    Formula Atom Agent common arbitrary → Model W Atom Agent → W → Prop
  | .atom a, M, w => M.valuation w a
  | .bot, _, _ => False
  | .neg φ, M, w => ¬ RealizeWith updateRelation φ M w
  | .and φ ψ, M, w => RealizeWith updateRelation φ M w ∧ RealizeWith updateRelation ψ M w
  | .box a φ, M, w => ∀ v, M.rel a w v → RealizeWith updateRelation φ M v
  | .commonKnowledge _ φ, M, w =>
    ∀ v, Relation.ReflTransGen (groupRel M Set.univ) w v → RealizeWith updateRelation φ M v
  | .after U φ, M, w =>
    RealizeWith updateRelation φ
      {M with rel := fun a s t ↦ M.rel a s t ∧ MatchesWith updateRelation U M a s t} w
  | .allUpdates _ φ, M, w => ∀ N, updateRelation M N → RealizeWith updateRelation φ N w
termination_by structural φ => φ

/-- Whether a clause of `U` for `a` has a true source guard at `s` and a true target guard
at `t`, both evaluated in the unchanged model. This does not test the original arrow. -/
def MatchesWith (updateRelation : Model W Atom Agent → Model W Atom Agent → Prop) :
    Update Atom Agent common arbitrary → Model W Atom Agent → Agent → W → W → Prop
  | .clause φ i ψ, M, a, s, t =>
    a = i ∧ RealizeWith updateRelation φ M s ∧ RealizeWith updateRelation ψ M t
  | .combine U V, M, a, s, t =>
    MatchesWith updateRelation U M a s t ∨ MatchesWith updateRelation V M a s t
termination_by structural U => U

end

/-- Apply an update with no arbitrary-update modality in its guards. -/
def applyBaseUpdate (U : Update Atom Agent common false) (M : Model W Atom Agent) :
    Model W Atom Agent :=
  {M with rel := fun a s t ↦ M.rel a s t ∧ MatchesWith (fun _ _ ↦ False) U M a s t}

/-- The model relation interpreting arbitrary updates: use a non-arbitrary update in the same
common-knowledge fragment. -/
def BaseUpdateRelation (common : Bool) (M N : Model W Atom Agent) : Prop :=
  ∃ U : Update Atom Agent common false, N = applyBaseUpdate U M

/-- Realization in AUL, AAUL, or their common-knowledge extensions, according to the flags. -/
def Formula.Realize (φ : Formula Atom Agent common arbitrary)
    (M : Model W Atom Agent) (w : W) : Prop :=
  RealizeWith (BaseUpdateRelation common) φ M w

/-- Apply an explicit update to the model, interpreting all guards in the old model. -/
def applyUpdate (U : Update Atom Agent common arbitrary) (M : Model W Atom Agent) :
    Model W Atom Agent :=
  {M with rel := fun a s t ↦ M.rel a s t ∧ MatchesWith (BaseUpdateRelation common) U M a s t}

/-- The explicit-update modality evaluates the postcondition in the updated model. -/
theorem realize_after (U : Update Atom Agent common arbitrary)
    (φ : Formula Atom Agent common arbitrary) (M : Model W Atom Agent) (w : W) :
    (.after U φ : Formula Atom Agent common arbitrary).Realize M w ↔
      φ.Realize (applyUpdate U M) w :=
  Iff.rfl

/-- The arbitrary-update modality ranges over exactly the updates without that modality. -/
theorem realize_allUpdates (φ : Formula Atom Agent common true) (M : Model W Atom Agent) (w : W) :
    (Formula.allUpdates rfl φ).Realize M w ↔
      ∀ U : Update Atom Agent common false, φ.Realize (applyBaseUpdate U M) w := by
  constructor
  · intro h U
    exact h (applyBaseUpdate U M) ⟨U, rfl⟩
  · rintro h _ ⟨U, rfl⟩
    exact h U

/-- An arrow-update formula is satisfiable if it holds at a world of some epistemic model.
The carrier lies in the maximum of the universes of atoms and agents. -/
def Satisfiable {Atom : Type u} {Agent : Type v} (φ : Formula Atom Agent common arbitrary) : Prop :=
  ∃ (V : Type (max u v)) (M : Model V Atom Agent) (w : V), φ.Realize M w

/-- An arrow-update formula is valid if it holds at every world of every epistemic model. -/
def Valid {Atom : Type u} {Agent : Type v} (φ : Formula Atom Agent common arbitrary) : Prop :=
  ∀ (V : Type (max u v)) (M : Model V Atom Agent) (w : V), φ.Realize M w

end Cslib.Epistemic.ArrowUpdates
