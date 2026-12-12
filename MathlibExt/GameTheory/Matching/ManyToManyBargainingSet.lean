/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.ManyToMany
import Mathlib.Tactic

/-!
# The individually rational core and the bargaining set of many-to-many matching

Echenique and Oviedo's individually rational blocks and core, objections, counterobjections and
bargaining set, for the markets and matchings of `ManyToMany`, and their first statement of
Theorem 6.4: setwise-stable matchings and the matchings of the bargaining set are fixed points of
the operator `T` of `ManyToMany`, with no assumption on the preferences.

## Main definitions

* `Matching.IsIndividuallyRationalBlock`, `Matching.IsIndividuallyRationalCore`: individually
  rational blocks and the individually rational core.
* `Matching.IsObjection`, `Matching.IsCounterobjection`, `Matching.IsInBargainingSet`: objections,
  counterobjections and the bargaining set.

## Main results

* `setwiseStable_and_bargainingSet_subset_fixPointSet`: `SW(P) ⊆ E(P)` and `B(P) ⊆ E(P)`.

## Implementation notes

The proof is Echenique and Oviedo's (Lemmas 12.1 and 12.2). If an individually rational matching
`μ` is not a fixed point, some firm `f`, say, has `Ch(U(f, μ)) ≠ μ(f)`. Then `f` with the workers
of `Ch(U(f, μ))` it does not have forms a setwise block of `μ`, in which each such worker takes its
choice from its firms and `f`, and the workers `f` drops drop `f`; that block is an objection with
no counterobjection, as every member's new set is its own choice. A worker's case is the firm's in
the market with the two sides exchanged.

## References

* F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
  Theoretical Economics 1 (2006), 233–273 (the published version, open access, the version read).
-/

@[expose] public section

set_option autoImplicit false

open Finset MathlibExt.Order

namespace MathlibExt.GameTheory.ManyToManyMatching

namespace Matching

variable {W F : Type*} [DecidableEq W] [DecidableEq F] (m : Market W F)

/-- **Individually rational block.** In a many-to-many matching market with workers $W$, firms
$F$ and preferences $P$, where $A \mathrel{P(s)} B$ says that agent $s$ prefers the set of
partners $A$ to $B$, $A \mathrel{R(s)} B$ that $A = B$ or $A \mathrel{P(s)} B$, and
$\mathrm{Ch}(S, P(s))$ is the most preferred subset of $S$, let $\mu$ be a matching. A block of
$\mu$ is a triple $\langle W', F', \mu' \rangle$ of a finite set $W' \subseteq W$, a finite set
$F' \subseteq F$ and a matching $\mu'$, with $W' \cup F' \ne \emptyset$, such that every
$s \in W' \cup F'$ has $\mu'(s) \subseteq W' \cup F'$ and $\mu'(s) \mathrel{R(s)} \mu(s)$, and some
$s \in W' \cup F'$ has $\mu'(s) \mathrel{P(s)} \mu(s)$. The block is *individually rational* if
$\mu'(s) = \mathrm{Ch}(\mu'(s), P(s))$ for every $s \in W' \cup F'$.

Source: introduced here, for the individually rational blocks of F. Echenique and J. Oviedo, *A
theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273,
Section 4.2, Definition 4.3 on p. 242 (the published version, open access, the version read), which
are stated there for finite sets of workers and firms. -/
def IsIndividuallyRationalBlock (μ : Matching W F) (W' : Finset W) (F' : Finset F)
    (μ' : Matching W F) : Prop :=
  μ.IsBlock m W' F' μ' ∧ (∀ w ∈ W', choice (m.prefW w) (μ'.firms w) = μ'.firms w) ∧
    ∀ f ∈ F', choice (m.prefF f) (μ'.workers f) = μ'.workers f

/-- **Individually rational core.** In a many-to-many matching market with workers $W$, firms
$F$ and preferences $P$, where $A \mathrel{P(s)} B$ says that agent $s$ prefers the set of
partners $A$ to $B$, $A \mathrel{R(s)} B$ that $A = B$ or $A \mathrel{P(s)} B$, and
$\mathrm{Ch}(S, P(s))$ is the most preferred subset of $S$, a matching $\mu$ is in the
*individually rational core* $\mathrm{IRC}(P)$ if it is individually rational,
$\mu(s) = \mathrm{Ch}(\mu(s), P(s))$ for every agent $s$, and has no individually rational block:
no triple $\langle W', F', \mu' \rangle$ of a finite set $W' \subseteq W$, a finite set
$F' \subseteq F$ and a matching $\mu'$, with $W' \cup F' \ne \emptyset$, such that every
$s \in W' \cup F'$ has $\mu'(s) \subseteq W' \cup F'$, $\mu'(s) \mathrel{R(s)} \mu(s)$ and
$\mu'(s) = \mathrm{Ch}(\mu'(s), P(s))$, and some $s \in W' \cup F'$ has
$\mu'(s) \mathrel{P(s)} \mu(s)$.

Source: introduced here, for the individually rational core of F. Echenique and J. Oviedo, *A theory
of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273, Section
4.2, Definition 4.4 on p. 242 (the published version, open access, the version read), which is
stated there for finite sets of workers and firms. -/
def IsIndividuallyRationalCore (μ : Matching W F) : Prop :=
  μ.IsIndividuallyRational m ∧
    ∀ (W' : Finset W) (F' : Finset F) (μ' : Matching W F),
      ¬ μ.IsIndividuallyRationalBlock m W' F' μ'

/-- **Objection.** In a many-to-many matching market with workers $W$, firms $F$ and preferences
$P$, where $A \mathrel{P(s)} B$ says that agent $s$ prefers the set of partners $A$ to $B$, an
objection to a matching $\mu$ is a triple $\langle W', F', \mu' \rangle$ of a finite set
$W' \subseteq W$, a finite set $F' \subseteq F$ and a matching $\mu'$, with
$W' \cup F' \ne \emptyset$, such that every $s \in W' \cup F'$ forms its new matches within
$W' \cup F'$, $\mu'(s) \setminus \mu(s) \subseteq W' \cup F'$, and strictly prefers its partners in
$\mu'$, $\mu'(s) \mathrel{P(s)} \mu(s)$: the conditions of a setwise block but the last.

Source: introduced here, for the objections of F. Echenique and J. Oviedo, *A theory of stability in
many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273, Section 4.3, Definition 4.5
on p. 242 (the published version, open access, the version read), which are stated there for finite
sets of workers and firms. -/
def IsObjection (μ : Matching W F) (W' : Finset W) (F' : Finset F) (μ' : Matching W F) : Prop :=
  (W'.Nonempty ∨ F'.Nonempty) ∧
    (∀ w ∈ W', μ'.firms w \ μ.firms w ⊆ F' ∧ (m.prefW w).lt (μ'.firms w) (μ.firms w)) ∧
    ∀ f ∈ F', μ'.workers f \ μ.workers f ⊆ W' ∧ (m.prefF f).lt (μ'.workers f) (μ.workers f)

/-- **Counterobjection.** In a many-to-many matching market with workers $W$, firms $F$ and
preferences $P$, where $A \mathrel{P(s)} B$ says that agent $s$ prefers the set of partners $A$ to
$B$, let $\langle W', F', \mu' \rangle$ be an objection to a matching. A counterobjection to it is
an objection $\langle W'', F'', \mu'' \rangle$ to $\mu'$ with $W'' \subseteq W'$ and
$F'' \subseteq F'$: a triple of a finite set $W''$, a finite set $F''$ and a matching $\mu''$, with
$W'' \cup F'' \ne \emptyset$, such that every $s \in W'' \cup F''$ has
$\mu''(s) \setminus \mu'(s) \subseteq W'' \cup F''$ and $\mu''(s) \mathrel{P(s)} \mu'(s)$.

Source: introduced here, for the counterobjections of F. Echenique and J. Oviedo, *A theory of
stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273, Section 4.3,
Definition 4.5 on p. 242 (the published version, open access, the version read), which are stated
there for finite sets of workers and firms. -/
def IsCounterobjection (μ' : Matching W F) (W' : Finset W) (F' : Finset F) (W'' : Finset W)
    (F'' : Finset F) (μ'' : Matching W F) : Prop :=
  μ'.IsObjection m W'' F'' μ'' ∧ W'' ⊆ W' ∧ F'' ⊆ F'

/-- **Bargaining set.** In a many-to-many matching market with workers $W$, firms $F$ and
preferences $P$, where $A \mathrel{P(s)} B$ says that agent $s$ prefers the set of partners $A$ to
$B$ and $\mathrm{Ch}(S, P(s))$ is the most preferred subset of $S$, the bargaining set
$\mathcal B(P)$ is the set of individually rational matchings $\mu$,
$\mu(s) = \mathrm{Ch}(\mu(s), P(s))$ for every agent $s$, every objection to which has a
counterobjection. An objection to $\mu$ is a triple $\langle W', F', \mu' \rangle$ of a finite set
$W' \subseteq W$, a finite set $F' \subseteq F$ and a matching $\mu'$, with
$W' \cup F' \ne \emptyset$, such that every $s \in W' \cup F'$ has
$\mu'(s) \setminus \mu(s) \subseteq W' \cup F'$ and $\mu'(s) \mathrel{P(s)} \mu(s)$; a
counterobjection to it is an objection $\langle W'', F'', \mu'' \rangle$ to $\mu'$ with
$W'' \subseteq W'$ and $F'' \subseteq F'$.

Source: introduced here, for the bargaining set of F. Echenique and J. Oviedo, *A theory of
stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273, Section 4.3,
Definition 4.6 on p. 242 (the published version, open access, the version read), which is stated
there for finite sets of workers and firms. -/
def IsInBargainingSet (μ : Matching W F) : Prop :=
  μ.IsIndividuallyRational m ∧
    ∀ (W' : Finset W) (F' : Finset F) (μ' : Matching W F), μ.IsObjection m W' F' μ' →
      ∃ (W'' : Finset W) (F'' : Finset F) (μ'' : Matching W F),
        μ'.IsCounterobjection m W' F' W'' F'' μ''

end Matching

/-! ### Proof helpers -/

section Helpers

variable {α : Type*}

-- No subset of a set that is its own choice is preferred to it.
private theorem not_lt_of_subset_of_choice_eq (P : StrictTotalOrder (Finset α)) {S T : Finset α}
    (hS : choice P S = S) (hT : T ⊆ S) : ¬ P.lt T S := by
  intro hlt
  by_cases h : T = S
  · rw [h] at hlt
    exact P.irrefl _ hlt
  · have h1 := (choice_spec P S).2 T hT (by rw [hS]; exact h)
    rw [hS] at h1
    exact P.irrefl _ (P.trans h1 hlt)

-- The choice from a superset of `S` that differs from `S` is preferred to `S`.
private theorem lt_of_choice_ne (P : StrictTotalOrder (Finset α)) {S U : Finset α}
    (hSU : S ⊆ U) (hne : choice P U ≠ S) : P.lt (choice P U) S :=
  (choice_spec P U).2 S hSU (Ne.symm hne)

end Helpers

section FirmCase

variable {W F : Type*} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F] (m : Market W F)

-- The firms of each worker in the block of the firm case: a worker of `Ch(U(f, μ), P(f))` takes
-- its choice from its firms and `f`, and every other worker drops `f`.
private noncomputable def blockFirms (μ : Matching W F) (f : F) (w : W) : Finset F :=
  if w ∈ choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) then
    choice (m.prefW w) (insert f (μ.firms w))
  else (μ.firms w).erase f

-- The matching of the block of the firm case.
private noncomputable def blockMatching (μ : Matching W F) (f : F) : Matching W F where
  firms := blockFirms m μ f
  workers g := univ.filter fun w => g ∈ blockFirms m μ f w
  mem_firms_iff w g := by simp

omit [Fintype F] [DecidableEq W] in
-- An individually rational matching gives each firm only workers willing to add it.
private theorem workers_subset_willingWorkers {μ : Matching W F}
    (hμ : μ.IsIndividuallyRational m) (f : F) :
    μ.workers f ⊆ m.willingWorkers μ.toPreMatching f := by
  intro w hw
  have hfw : f ∈ μ.firms w := (μ.mem_firms_iff w f).mpr hw
  refine mem_filter.mpr ⟨mem_univ w, ?_⟩
  change f ∈ choice (m.prefW w) (insert f (μ.firms w))
  rw [insert_eq_of_mem hfw, hμ.1 w]
  exact hfw

omit [Fintype F] in
-- In the block of the firm case, the firm takes its choice from the workers willing to add it.
private theorem blockMatching_workers_self (μ : Matching W F) (f : F) :
    (blockMatching m μ f).workers f =
      choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) := by
  ext w
  change w ∈ univ.filter (fun w => f ∈ blockFirms m μ f w) ↔ _
  rw [mem_filter, blockFirms]
  simp only [mem_univ, true_and]
  split_ifs with hw
  · simp only [hw, iff_true]
    exact (mem_filter.mp (choice_subset _ _ hw)).2
  · simp [hw]

omit [Fintype F] in
-- The block of the firm case is a setwise block.
private theorem isSetwiseBlock_blockMatching {μ : Matching W F}
    (hμ : μ.IsIndividuallyRational m) {f : F}
    (hf : choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) ≠ μ.workers f) :
    μ.IsSetwiseBlock m (choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) \ μ.workers f) {f}
      (blockMatching m μ f) := by
  set C := choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) with hC
  refine ⟨Or.inr (singleton_nonempty f), fun w hw => ?_, fun g hg => ?_⟩
  · obtain ⟨hwC, hwf⟩ := mem_sdiff.mp hw
    have hfirms : (blockMatching m μ f).firms w = choice (m.prefW w) (insert f (μ.firms w)) := by
      change blockFirms m μ f w = _
      rw [blockFirms]
      exact ite_eq_left_of_eq_true _ _ (eq_true hwC)
    have hfC : f ∈ choice (m.prefW w) (insert f (μ.firms w)) :=
      (mem_filter.mp (choice_subset _ _ hwC)).2
    have hfμ : f ∉ μ.firms w := fun h => hwf ((μ.mem_firms_iff w f).mp h)
    rw [hfirms]
    refine ⟨fun x hx => ?_, lt_of_choice_ne _ (subset_insert f _) fun h => hfμ (h ▸ hfC),
      choice_choice _ _⟩
    obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp (choice_subset _ _ hx1) with h | h
    · exact mem_singleton.mpr h
    · exact absurd h hx2
  · rw [mem_singleton.mp hg, blockMatching_workers_self]
    exact ⟨subset_rfl, lt_of_choice_ne _ (workers_subset_willingWorkers m hμ f) hf,
      choice_choice _ _⟩

omit [Fintype W] [Fintype F] in
-- A setwise block is an objection.
private theorem isObjection_of_isSetwiseBlock {μ μ' : Matching W F} {W' : Finset W}
    {F' : Finset F} (h : μ.IsSetwiseBlock m W' F' μ') : μ.IsObjection m W' F' μ' :=
  ⟨h.1, fun w hw => ⟨(h.2.1 w hw).1, (h.2.1 w hw).2.1⟩,
    fun f hf => ⟨(h.2.2 f hf).1, (h.2.2 f hf).2.1⟩⟩

omit [Fintype F] in
-- The block of the firm case has no counterobjection.
private theorem not_isCounterobjection_blockMatching (μ : Matching W F) (f : F)
    (W'' : Finset W) (F'' : Finset F) (μ'' : Matching W F) :
    ¬ (blockMatching m μ f).IsCounterobjection m
      (choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) \ μ.workers f) {f} W'' F'' μ'' := by
  set C := choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) with hC
  rintro ⟨hobj, hW, hF⟩
  by_cases hfF : f ∈ F''
  · obtain ⟨hsub, hlt⟩ := hobj.2.2 f hfF
    rw [blockMatching_workers_self] at hsub hlt
    refine not_lt_of_subset_of_choice_eq _ (choice_choice _ _) (fun x hx => ?_) hlt
    by_contra hxC
    exact hxC (mem_sdiff.mp (hW (hsub (mem_sdiff.mpr ⟨hx, hxC⟩)))).1
  · have hFe : ∀ g, g ∉ F'' := fun g hg => hfF (mem_singleton.mp (hF hg) ▸ hg)
    obtain ⟨w, hw⟩ := hobj.1.resolve_right fun ⟨g, hg⟩ => hFe g hg
    obtain ⟨hsub, hlt⟩ := hobj.2.1 w hw
    have hwC : w ∈ C := (mem_sdiff.mp (hW hw)).1
    have hfirms : (blockMatching m μ f).firms w = choice (m.prefW w) (insert f (μ.firms w)) := by
      change blockFirms m μ f w = _
      rw [blockFirms]
      exact ite_eq_left_of_eq_true _ _ (eq_true hwC)
    rw [hfirms] at hsub hlt
    refine not_lt_of_subset_of_choice_eq _ (choice_choice _ _) (fun x hx => ?_) hlt
    by_contra hxC
    exact hFe x (hsub (mem_sdiff.mpr ⟨hx, hxC⟩))

omit [Fintype F] in
-- An individually rational matching at which some firm's choice from the workers willing to add
-- it is not its set of workers is neither setwise stable nor in the bargaining set.
private theorem not_isSetwiseStable_and_not_isInBargainingSet_of_firm {μ : Matching W F}
    (hμ : μ.IsIndividuallyRational m) {f : F}
    (hf : choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) ≠ μ.workers f) :
    ¬ μ.IsSetwiseStable m ∧ ¬ μ.IsInBargainingSet m := by
  have hb := isSetwiseBlock_blockMatching m hμ hf
  refine ⟨fun h => h.2 _ _ _ hb, fun h => ?_⟩
  obtain ⟨W'', F'', μ'', hc⟩ := h.2 _ _ _ (isObjection_of_isSetwiseBlock m hb)
  exact not_isCounterobjection_blockMatching m μ f W'' F'' μ'' hc

end FirmCase

section Swap

variable {W F : Type*} [DecidableEq W] [DecidableEq F] (m : Market W F)

-- The market with the roles of the workers and the firms exchanged.
private def Market.swap : Market F W := ⟨m.prefF, m.prefW⟩

-- A matching with the roles of the workers and the firms exchanged.
private def Matching.swap (μ : Matching W F) : Matching F W :=
  ⟨μ.workers, μ.firms, fun f w => (μ.mem_firms_iff w f).symm⟩

omit [DecidableEq W] [DecidableEq F] in
private theorem isIndividuallyRational_swap {μ : Matching W F}
    (h : μ.IsIndividuallyRational m) : μ.swap.IsIndividuallyRational m.swap :=
  ⟨h.2, h.1⟩

private theorem isSetwiseBlock_swap {μ μ' : Matching W F} {W' : Finset W} {F' : Finset F}
    (h : μ.swap.IsSetwiseBlock m.swap F' W' μ'.swap) : μ.IsSetwiseBlock m W' F' μ' :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private theorem isObjection_swap {μ μ' : Matching W F} {W' : Finset W} {F' : Finset F}
    (h : μ.IsObjection m W' F' μ') : μ.swap.IsObjection m.swap F' W' μ'.swap :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private theorem isObjection_of_swap {μ μ' : Matching W F} {W' : Finset W} {F' : Finset F}
    (h : μ.swap.IsObjection m.swap F' W' μ'.swap) : μ.IsObjection m W' F' μ' :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private theorem isSetwiseStable_swap {μ : Matching W F} (h : μ.IsSetwiseStable m) :
    μ.swap.IsSetwiseStable m.swap :=
  ⟨isIndividuallyRational_swap m h.1, fun F' W' ν hb =>
    h.2 W' F' ν.swap (isSetwiseBlock_swap m (μ' := ν.swap) hb)⟩

private theorem isInBargainingSet_swap {μ : Matching W F} (h : μ.IsInBargainingSet m) :
    μ.swap.IsInBargainingSet m.swap := by
  refine ⟨isIndividuallyRational_swap m h.1, fun F' W' ν hobj => ?_⟩
  obtain ⟨W'', F'', μ'', ⟨hobj', hW, hF⟩⟩ :=
    h.2 W' F' ν.swap (isObjection_of_swap m (μ' := ν.swap) hobj)
  exact ⟨F'', W'', μ''.swap, isObjection_swap m (μ := ν.swap) hobj', hF, hW⟩

end Swap

section Theorem

variable {W F : Type*} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F] (m : Market W F)

omit [Fintype W] in
-- An individually rational matching at which some worker's choice from the firms willing to hire
-- it is not its set of firms is neither setwise stable nor in the bargaining set.
private theorem not_isSetwiseStable_and_not_isInBargainingSet_of_worker {μ : Matching W F}
    (hμ : μ.IsIndividuallyRational m) {w : W}
    (hw : choice (m.prefW w) (m.willingFirms μ.toPreMatching w) ≠ μ.firms w) :
    ¬ μ.IsSetwiseStable m ∧ ¬ μ.IsInBargainingSet m := by
  have h := not_isSetwiseStable_and_not_isInBargainingSet_of_firm (Market.swap m)
    (μ := Matching.swap μ) (isIndividuallyRational_swap m hμ) (f := w) hw
  exact ⟨fun hs => h.1 (isSetwiseStable_swap m hs), fun hb => h.2 (isInBargainingSet_swap m hb)⟩

-- A setwise-stable matching, or one in the bargaining set, is a fixed point.
private theorem toPreMatching_mem_fixPointSet {μ : Matching W F}
    (h : μ.IsSetwiseStable m ∨ μ.IsInBargainingSet m) : μ.toPreMatching ∈ m.fixPointSet := by
  have hμ : μ.IsIndividuallyRational m := h.elim (fun h => h.1) fun h => h.1
  have hf : ∀ f, choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) = μ.workers f :=
    fun f => by
      by_contra hne
      obtain ⟨h1, h2⟩ := not_isSetwiseStable_and_not_isInBargainingSet_of_firm m hμ hne
      exact h.elim h1 h2
  have hw : ∀ w, choice (m.prefW w) (m.willingFirms μ.toPreMatching w) = μ.firms w :=
    fun w => by
      by_contra hne
      obtain ⟨h1, h2⟩ := not_isSetwiseStable_and_not_isInBargainingSet_of_worker m hμ hne
      exact h.elim h1 h2
  change PreMatching.mk (fun f => choice (m.prefF f) (m.willingWorkers μ.toPreMatching f))
    (fun w => choice (m.prefW w) (m.willingFirms μ.toPreMatching w)) = μ.toPreMatching
  rw [show (fun f => choice (m.prefF f) (m.willingWorkers μ.toPreMatching f)) = μ.workers from
      funext hf,
    show (fun w => choice (m.prefW w) (m.willingFirms μ.toPreMatching w)) = μ.firms from
      funext hw]
  rfl

/-- **Setwise stable and bargaining-set matchings are fixed points.** In a many-to-many matching
market with a finite set $W$ of workers, a finite set $F$ of firms and strict preferences $P$, where
$A \mathrel{P(s)} B$ says that agent $s$ prefers the set of partners $A$ to $B$ and
$\mathrm{Ch}(S, P(s))$ is the most preferred subset of $S$, let $\mathcal E(P)$ be the fix-point set
of the operator $T$ on pre-matchings, where a pre-matching $\nu$ gives each firm $f$ a set $\nu(f)$
of workers and each worker $w$ a set $\nu(w)$ of firms, with no consistency asked:
$(T\nu)(f) = \mathrm{Ch}(U(f, \nu), P(f))$ and $(T\nu)(w) = \mathrm{Ch}(V(w, \nu), P(w))$, where
$U(f, \nu)$ is the set of workers $w$ with $f \in \mathrm{Ch}(\nu(w) \cup \{f\}, P(w))$ and
$V(w, \nu)$ the set of firms $f$ with $w \in \mathrm{Ch}(\nu(f) \cup \{w\}, P(f))$; a matching $\mu$
is read as the pre-matching of its sets of partners. A matching $\mu$ is individually rational if
$\mu(s) = \mathrm{Ch}(\mu(s), P(s))$ for every agent $s$. An objection to $\mu$ is a triple
$\langle W', F', \mu' \rangle$ of finite sets $W' \subseteq W$ and $F' \subseteq F$, with
$W' \cup F' \ne \emptyset$, and a matching $\mu'$ such that every $s \in W' \cup F'$ has
$\mu'(s) \setminus \mu(s) \subseteq W' \cup F'$ and $\mu'(s) \mathrel{P(s)} \mu(s)$. It is a setwise
block if moreover $\mu'(s) = \mathrm{Ch}(\mu'(s), P(s))$ for every such $s$, and a counterobjection
to it is an objection $\langle W'', F'', \mu'' \rangle$ to $\mu'$ with $W'' \subseteq W'$ and
$F'' \subseteq F'$. Let $\mathrm{SW}(P)$ be the set of individually rational matchings with no
setwise block, and $\mathcal B(P)$ the bargaining set, the set of individually rational matchings
every objection to which has a counterobjection. Then, for arbitrary strict preferences,
$\mathrm{SW}(P) \subseteq \mathcal E(P)$ and $\mathcal B(P) \subseteq \mathcal E(P)$.

Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
Theoretical Economics 1 (2006), 233–273, Section 6.2, the first statement of Theorem 6.4 on p. 246,
and Section 12, Lemmas 12.1 and 12.2 with their proofs on pp. 262–263 (the published version, open
access, the version read), which are stated there for finite sets of workers and firms with strict
preferences over sets of partners. -/
theorem setwiseStable_and_bargainingSet_subset_fixPointSet :
    Matching.toPreMatching '' {μ : Matching W F | μ.IsSetwiseStable m} ⊆ m.fixPointSet ∧
      Matching.toPreMatching '' {μ : Matching W F | μ.IsInBargainingSet m} ⊆ m.fixPointSet := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    exact toPreMatching_mem_fixPointSet m (Or.inl hμ)
  · rintro _ ⟨μ, hμ, rfl⟩
    exact toPreMatching_mem_fixPointSet m (Or.inr hμ)

end Theorem

end MathlibExt.GameTheory.ManyToManyMatching
