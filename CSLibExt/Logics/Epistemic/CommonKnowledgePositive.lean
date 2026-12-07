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

public import CSLibExt.Logics.Epistemic.Basic

/-!
# Positive-length common knowledge

`CommonPos G P` holds at a world when `P` holds at every world reachable by a
positive-length chain of `G`-steps (at least one step). This is the convention
of R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi, *Reasoning About
Knowledge*, MIT Press, 1995, Chapter 2. It contrasts with the `C_G` modality
of `Sat`, which uses the zero-step convention: `C_G φ` also requires `φ` at
the starting world itself.

The two conventions agree at a world whenever the group can take a step from
that world back to itself (`commonPos_iff_commonZero_of_self`); in particular
they agree everywhere when some group member's relation is reflexive. Without
such a self-loop they can disagree: with no outgoing group steps at all, the
positive-length operator holds vacuously while the zero-step one can fail.

No new syntax is introduced: the operators are semantic predicates over
`World → Prop`, with `sat_commonPos_iff` bridging back to `C_G` formulas.
-/

@[expose] public section

namespace Cslib
namespace Epistemic

/-- At `w`, for every `i ∈ G` and every `v`, `M.rel i w v` implies `P v`.
No global reflexivity or nonempty-group premise is assumed.
Source: R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi (1995)
§2.1 truth clause for `K_i` and §2.2 truth clause for `E_G`; arbitrary
predicates and agent sets including empty are the local formulation. -/
def EverybodyKnows {World Atom Agent : Type*} (M : Model World Atom Agent)
    (G : Set Agent) (P : World → Prop) (w : World) : Prop :=
  ∀ i ∈ G, ∀ v, M.rel i w v → P v

/-- `P` holds at every world reachable from `w` by zero or more `G`-steps;
a `G`-step is `M.rel i` for some `i ∈ G`. The length-zero path includes
`w` with no self-loop required.
Source: J. Y. Halpern and Y. Moses (1984) p. 51 item (v) for present
truth; the reflexive-transitive-closure implementation is local. -/
def CommonZero {World Atom Agent : Type*} (M : Model World Atom Agent)
    (G : Set Agent) (P : World → Prop) (w : World) : Prop :=
  ∀ v, Relation.ReflTransGen (groupRel M G) w v → P v

/-- `P` holds at every world reachable from `w` by one or more `G`-steps,
with no extra `P w` conjunct; a `G`-step is `M.rel i` for some `i ∈ G`.
Source: R. Fagin et al. (1995) §2.2 `G`-reachability and Lemma 2.2.1(b),
whose proof permits arbitrary binary relations; arbitrary predicates
and groups including empty are local. -/
def CommonPos {World Atom Agent : Type*} (M : Model World Atom Agent)
    (G : Set Agent) (P : World → Prop) (w : World) : Prop :=
  ∀ v, Relation.TransGen (groupRel M G) w v → P v

/-- `Sat M (.common G φ) w` iff `CommonZero M G (fun v => Sat M φ v) w`;
the repository formula checks all endpoints of zero-or-more `G`-steps.
Source: derived here by unfolding this repository's `Sat` and
`CommonZero`. -/
theorem sat_common_iff_commonZero {World Atom Agent : Type*}
    (M : Model World Atom Agent) {G : Set Agent} {φ : Formula Atom Agent}
    {w : World} :
    Sat M (.common G φ) w ↔ CommonZero M G (fun v => Sat M φ v) w :=
  Iff.rfl

/-- At each `w`, `CommonZero M G P w` iff both `P w` and
`CommonPos M G P w` hold, for arbitrary `P` and `G`.
Source: J. Y. Halpern and Y. Moses (1984) p. 51 item (v) for current
truth plus positive iterations and R. Fagin et al. (1995) §2.2 Lemma
2.2.1(b) for the positive reading; the equivalence of the two native
closures is derived here. -/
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

/-- `CommonPos M G P w` iff for every `i ∈ G` and every `v` with
`M.rel i w v`, `CommonZero M G P v` holds, where the latter checks `P`
at every endpoint reachable from `v` by zero or more `G`-steps,
including `v` itself; a `G`-step is `M.rel i` for some `i ∈ G`.
Source: derived here by splitting a positive path into one `G`-step plus
a possibly empty suffix; R. Fagin et al. (1995) §2.2 Lemma 2.2.1(b)
gives the positive-path convention. -/
theorem commonPos_iff_everybodyKnows_commonZero {World Atom Agent : Type*}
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

/-- `CommonPos M G P w` iff at each one-step successor through a member
of `G`, both `P` and `CommonPos M G P` hold at that successor; that is
a `G`-step is `M.rel i` for some `i ∈ G`. No `P w` appears on the right.
Source: R. Fagin et al. (1995) §2.4 Theorem 2.4.2(b) Fixed-Point Axiom
for formulas and nonempty groups; the arbitrary-predicate and
arbitrary-group form is derived here. -/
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
    rw [commonPos_iff_everybodyKnows_commonZero]
    intro i hi v hrel
    rw [commonZero_iff]
    exact hek i hi v hrel

/-- If for every world `u` with `Q u`, every successor `v` with
`M.rel i u v` for some `i ∈ G` satisfies both `P v` and `Q v`, then
for every `w` with `Q w`, `CommonPos M G P w` holds; that is `P` holds
at every endpoint reachable from `w` by one or more `G`-steps, where a
`G`-step is `M.rel i` for some `i ∈ G`.
Source: R. Fagin et al. (1995) §2.4 Theorem 2.4.2(c) Induction Rule with
φ as `Q` and ψ as `P`; the predicate and arbitrary-group version is
derived here. -/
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

/-- For the empty group `G = ∅`, `CommonPos M ∅ P w` holds for every `P`
and every `w`, since no positive path can start; no assumption that the
type `Agent` is empty is made.
Source: derived here; R. Fagin et al. (1995) §2.2 states the operator
only for nonempty groups in a finite agent index set. -/
theorem commonPos_empty {World Atom Agent : Type*} (M : Model World Atom Agent)
    {P : World → Prop} {w : World} : CommonPos M ∅ P w := by
  intro v h
  induction h with
  | single hst =>
      obtain ⟨_, hi, _⟩ := hst
      exact False.elim hi
  | tail _ h2 _ =>
      obtain ⟨_, hi, _⟩ := h2
      exact False.elim hi

/-- For the empty group, `CommonZero M ∅ P w` iff `P w`; only the
length-zero endpoint remains, with no assumption on `Agent`.
Source: derived here from reflexive-transitive reachability on the
empty group relation. -/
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

/-- For agent `i`, `groupRel M {i} = M.rel i` as binary relations, so they
agree at every ordered pair of worlds, with no frame axiom assumed.
Source: derived here from this repository's existential definition of
`groupRel`. -/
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

/-- `CommonPos M {i} P w` iff `P v` for every `v` reachable from `w` by
one or more `M.rel i` steps.
Source: R. Fagin et al. (1995) §2.2 Lemma 2.2.1(b) for positive group
paths at `{i}`; the singleton identification via `groupRel_singleton`
is derived here. -/
theorem commonPos_singleton_groupRel {World Atom Agent : Type*}
    (M : Model World Atom Agent) {i : Agent} {P : World → Prop} {w : World} :
    CommonPos M {i} P w ↔ ∀ v, Relation.TransGen (M.rel i) w v → P v := by
  unfold CommonPos
  rw [groupRel_singleton M]

/-- If `M.rel i` is transitive, `CommonPos M {i} P w` iff `P v` for every
`v` with `M.rel i w v`; no reflexivity and no `P w` is required.
Source: derived here by collapsing the positive transitive closure of
a transitive relation; background is R. Fagin et al. (1995) §2.2 Lemma
2.2.1(b). -/
theorem commonPos_singleton_transitive {World Atom Agent : Type*}
    (M : Model World Atom Agent) {i : Agent} {P : World → Prop} {w : World}
    [IsTrans World (M.rel i)] :
    CommonPos M {i} P w ↔ ∀ v, M.rel i w v → P v := by
  rw [commonPos_singleton_groupRel, Relation.transGen_eq_self]

/-- When `M.rel i` is transitive, `CommonZero M {i} P w` iff `P w` and
`P v` for every `v` with `M.rel i w v`; both conjuncts are needed
without reflexivity.
Source: derived here from `commonZero_iff` and the transitive
singleton positive result. -/
theorem commonZero_singleton_transitive {World Atom Agent : Type*}
    (M : Model World Atom Agent) {i : Agent} {P : World → Prop} {w : World}
    [IsTrans World (M.rel i)] :
    CommonZero M {i} P w ↔ P w ∧ ∀ v, M.rel i w v → P v := by
  rw [commonZero_iff, commonPos_singleton_transitive M]

/-- If `M.rel i` is transitive and reflexive at every world, that is
`∀ u, M.rel i u u`, then `CommonZero M {i} P w` iff `P v` for every `v`
with `M.rel i w v`; the universal condition already covers `w` and no
symmetry is assumed.
Source: derived here from the zero-step transitive singleton result
plus reflexivity. -/
theorem commonZero_singleton_transitive_refl {World Atom Agent : Type*}
    (M : Model World Atom Agent) {i : Agent} {P : World → Prop} {w : World}
    [IsTrans World (M.rel i)] (hrefl : ∀ u, M.rel i u u) :
    CommonZero M {i} P w ↔ ∀ v, M.rel i w v → P v := by
  rw [commonZero_singleton_transitive M]
  constructor
  · exact And.right
  · intro hK
    exact ⟨hK w (hrefl w), hK⟩

/-- At a world `w`, if there exists `i ∈ G` with `M.rel i w w`, then
`CommonPos M G P w` iff `CommonZero M G P w`; this sufficient local
self-loop condition is not global reflexivity.
Source: derived here by using that one-step self-loop to cover the
length-zero endpoint. -/
theorem commonPos_iff_commonZero_of_self {World Atom Agent : Type*}
    (M : Model World Atom Agent) {G : Set Agent} {P : World → Prop}
    {w : World} (h : ∃ i ∈ G, M.rel i w w) :
    CommonPos M G P w ↔ CommonZero M G P w := by
  constructor
  · intro hpos v hreach
    rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨u, hstep, huv⟩
    · obtain ⟨i, hi, hrefl⟩ := h
      exact hpos w (Relation.TransGen.single ⟨i, hi, hrefl⟩)
    · exact hpos v (Relation.TransGen.head' hstep huv)
  · intro hzero v htrans
    exact hzero v htrans.to_reflTransGen

/-- `φ` holds at every world from `w` by at least one `G`-step, where a
`G`-step is `M.rel i` for some `i ∈ G`, iff for every `i ∈ G` and `v`
with `M.rel i w v`, `.common G φ` holds at `v`, whose `Sat` uses zero
or more steps from `v`; no new syntax is added.
Source: derived here from the positive-path/zero-suffix bridge and this
repository's `Sat` clause. -/
theorem sat_commonPos_iff {World Atom Agent : Type*}
    (M : Model World Atom Agent) {G : Set Agent} {φ : Formula Atom Agent}
    {w : World} :
    CommonPos M G (fun v => Sat M φ v) w ↔
      ∀ i ∈ G, ∀ v, M.rel i w v → Sat M (.common G φ) v := by
  rw [commonPos_iff_everybodyKnows_commonZero]
  constructor
  · intro h i hi v hrel
    rw [sat_common_iff_commonZero]
    exact h i hi v hrel
  · intro h i hi v hrel
    rw [← sat_common_iff_commonZero]
    exact h i hi v hrel

end Epistemic
end Cslib
