/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Positive-length common knowledge
-/
module

public import CSLibExt.Logics.Epistemic.CommonKnowledge

/-!
# Positive-length common knowledge

`CommonPos G P` holds at a world when `P` holds at every world reachable by a
positive-length chain of `G`-steps (at least one step). This is the convention
of R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi, *Reasoning About
Knowledge*, MIT Press, 1995, Chapter 2. It contrasts with the landed `C_G`
operator, which uses the zero-step convention: `C_G φ` also requires `φ` at
the starting world itself.

The two conventions agree at a world whenever the group can take a step from
that world back to itself (`commonPos_eq_commonZero_of_self`); in particular
they agree everywhere when some group member's relation is reflexive. Without
such a self-loop they can disagree: with no outgoing group steps at all, the
positive-length operator holds vacuously while the zero-step one can fail.

No new syntax is introduced: the operators are semantic predicates over
`World → Prop`, with `sat_commonPos_iff` bridging back to `C_G` formulas.
-/

@[expose] public section

namespace Cslib
namespace Epistemic

/-- Everybody in `G` knows `P` at `w`: each member's successors satisfy `P`. -/
def EverybodyKnows {World Atom Agent : Type*} (M : Model World Atom Agent)
    (G : Set Agent) (P : World → Prop) (w : World) : Prop :=
  ∀ i ∈ G, ∀ v, M.rel i w v → P v

/-- Zero-step common knowledge: `P` holds at every world reachable from `w`
by a finite chain of `G`-steps, zero steps included. -/
def CommonZero {World Atom Agent : Type*} (M : Model World Atom Agent)
    (G : Set Agent) (P : World → Prop) (w : World) : Prop :=
  ∀ v, Relation.ReflTransGen (groupRel M G) w v → P v

/-- Positive-length common knowledge: `P` holds at every world reachable
from `w` by at least one `G`-step. -/
def CommonPos {World Atom Agent : Type*} (M : Model World Atom Agent)
    (G : Set Agent) (P : World → Prop) (w : World) : Prop :=
  ∀ v, Relation.TransGen (groupRel M G) w v → P v

/-- The landed `C_G` operator is the zero-step predicate. -/
theorem sat_common_iff_commonZero {World Atom Agent : Type*}
    (M : Model World Atom Agent) {G : Set Agent} {φ : Formula Atom Agent}
    {w : World} :
    Sat M (.common G φ) w ↔ CommonZero M G (fun v => Sat M φ v) w :=
  Iff.rfl

/-- Zero-step unfolds into here plus positive-length. -/
theorem commonZero_iff {World Atom Agent : Type*} (M : Model World Atom Agent)
    {G : Set Agent} {P : World → Prop} {w : World} :
    CommonZero M G P w ↔ P w ∧ CommonPos M G P w := by
  constructor
  · intro h
    exact ⟨h w Relation.ReflTransGen.refl,
      fun v hv => h v hv.to_reflTransGen⟩
  · rintro ⟨h0, hpos⟩ v h
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨u, hstep, huv⟩
    · exact h0
    · exact hpos v (Relation.TransGen.head' hstep huv)

/-- Positive-length is everybody knowing the zero-step closure. -/
theorem commonPos_iff_everybody_commonZero {World Atom Agent : Type*}
    (M : Model World Atom Agent) {G : Set Agent} {P : World → Prop}
    {w : World} :
    CommonPos M G P w ↔ EverybodyKnows M G (CommonZero M G P) w := by
  constructor
  · intro hpos i hi v hrel u huv
    exact hpos u (Relation.TransGen.head' ⟨i, hi, hrel⟩ huv)
  · intro hek v htrans
    obtain ⟨u, hstep, huv⟩ := Relation.TransGen.head'_iff.mp htrans
    obtain ⟨i, hi, hrel⟩ := hstep
    exact hek i hi u hrel v huv

/-- Positive-length fixed-point unfolding. -/
theorem commonPos_unfold {World Atom Agent : Type*} (M : Model World Atom Agent)
    {G : Set Agent} {P : World → Prop} {w : World} :
    CommonPos M G P w ↔
      EverybodyKnows M G (fun v => P v ∧ CommonPos M G P v) w := by
  constructor
  · intro hpos i hi v hrel
    refine ⟨hpos v (Relation.TransGen.single ⟨i, hi, hrel⟩), ?_⟩
    intro u htrans
    exact hpos u ((Relation.TransGen.single ⟨i, hi, hrel⟩).trans htrans)
  · intro hek
    rw [commonPos_iff_everybody_commonZero]
    intro i hi v hrel
    rw [commonZero_iff]
    exact hek i hi v hrel

/-- Greatest-fixed-point induction: any predicate preserved along single
steps (together with `P`) implies positive-length knowledge of `P`. -/
theorem commonPos_greatest {World Atom Agent : Type*} (M : Model World Atom Agent)
    {G : Set Agent} {P Q : World → Prop} :
    (∀ u, Q u → EverybodyKnows M G (fun v => P v ∧ Q v) u) →
      ∀ w, Q w → CommonPos M G P w := by
  intro hstep w hw v htrans
  have hPQ : ∀ {a b}, Relation.TransGen (groupRel M G) a b → Q a → P b ∧ Q b := by
    intro a b h
    induction h with
    | single hst =>
        intro hQa
        obtain ⟨i, hi, hrel⟩ := hst
        exact hstep _ hQa i hi _ hrel
    | tail _ h2 ih =>
        intro hQa
        obtain ⟨i, hi, hrel⟩ := h2
        exact hstep _ (ih hQa).2 i hi _ hrel
  exact (hPQ htrans hw).1

/-- With no agents, positive-length holds vacuously. -/
theorem commonPos_empty {World Atom Agent : Type*} (M : Model World Atom Agent)
    {P : World → Prop} {w : World} : CommonPos M ∅ P w ↔ True := by
  constructor
  · intro _; trivial
  · intro _ v h
    induction h with
    | single hst =>
        obtain ⟨_, hi, _⟩ := hst
        exact False.elim hi
    | tail _ h2 _ =>
        obtain ⟨_, hi, _⟩ := h2
        exact False.elim hi

/-- With no agents, zero-step is just the predicate here. -/
theorem commonZero_empty {World Atom Agent : Type*} (M : Model World Atom Agent)
    {P : World → Prop} {w : World} : CommonZero M ∅ P w ↔ P w := by
  constructor
  · intro h; exact h w Relation.ReflTransGen.refl
  · intro h0 v h
    induction h with
    | refl => exact h0
    | tail _ h2 _ =>
        obtain ⟨_, hi, _⟩ := h2
        exact False.elim hi

/-- A singleton group's step relation is the member's relation. -/
theorem groupRel_singleton {World Atom Agent : Type*} (M : Model World Atom Agent)
    {i : Agent} : groupRel M {i} = M.rel i := by
  funext w v
  apply propext
  constructor
  · rintro ⟨j, hj, hrel⟩
    have hj' : j = i := hj
    subst hj'
    exact hrel
  · intro hrel
    exact ⟨i, rfl, hrel⟩

/-- Singleton positive-length uses the member's relation directly. -/
theorem commonPos_singleton_groupRel {World Atom Agent : Type*}
    (M : Model World Atom Agent) {i : Agent} {P : World → Prop} {w : World} :
    CommonPos M {i} P w ↔ ∀ v, Relation.TransGen (M.rel i) w v → P v := by
  unfold CommonPos
  rw [groupRel_singleton M]

/-- Singleton positive-length is one-step knowledge when the member relation
is transitive. -/
theorem commonPos_singleton_transitive {World Atom Agent : Type*}
    (M : Model World Atom Agent) {i : Agent} {P : World → Prop} {w : World}
    (h : IsTrans _ (M.rel i)) :
    CommonPos M {i} P w ↔ ∀ v, M.rel i w v → P v := by
  have := h
  rw [commonPos_singleton_groupRel, Relation.transGen_eq_self]

/-- Singleton zero-step under transitivity: here plus one-step knowledge. -/
theorem commonZero_singleton_transitive {World Atom Agent : Type*}
    (M : Model World Atom Agent) {i : Agent} {P : World → Prop} {w : World}
    (h : IsTrans _ (M.rel i)) :
    CommonZero M {i} P w ↔ P w ∧ ∀ v, M.rel i w v → P v := by
  rw [commonZero_iff, commonPos_singleton_transitive M h]

/-- Singleton zero-step under transitivity and reflexivity is one-step
knowledge. -/
theorem commonZero_singleton_transitive_refl {World Atom Agent : Type*}
    (M : Model World Atom Agent) {i : Agent} {P : World → Prop} {w : World}
    (h : IsTrans _ (M.rel i)) (hrefl : ∀ u, M.rel i u u) :
    CommonZero M {i} P w ↔ ∀ v, M.rel i w v → P v := by
  rw [commonZero_singleton_transitive M h]
  constructor
  · exact And.right
  · intro hK
    exact ⟨hK w (hrefl w), hK⟩

/-- With a self-loop at `w`, both conventions agree there. -/
theorem commonPos_eq_commonZero_of_self {World Atom Agent : Type*}
    (M : Model World Atom Agent) {G : Set Agent} {P : World → Prop}
    {w : World} :
    (∃ i ∈ G, M.rel i w w) → (CommonPos M G P w ↔ CommonZero M G P w) := by
  intro hself
  constructor
  · intro hpos v h
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨u, hstep, huv⟩
    · obtain ⟨i, hi, hrefl⟩ := hself
      exact hpos w (Relation.TransGen.single ⟨i, hi, hrefl⟩)
    · exact hpos v (Relation.TransGen.head' hstep huv)
  · intro hzero v htrans
    exact hzero v htrans.to_reflTransGen

/-- Positive-length for formulas is everybody knowing `C_G`. -/
theorem sat_commonPos_iff {World Atom Agent : Type*}
    (M : Model World Atom Agent) {G : Set Agent} {φ : Formula Atom Agent}
    {w : World} :
    CommonPos M G (fun v => Sat M φ v) w ↔
      ∀ i ∈ G, ∀ v, M.rel i w v → Sat M (.common G φ) v := by
  rw [commonPos_iff_everybody_commonZero]
  constructor
  · intro h i hi v hrel
    rw [sat_common_iff_commonZero]
    exact h i hi v hrel
  · intro h i hi v hrel
    rw [← sat_common_iff_commonZero]
    exact h i hi v hrel

end Epistemic
end Cslib
