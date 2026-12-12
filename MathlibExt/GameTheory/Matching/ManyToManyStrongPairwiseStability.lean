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
# Strong pairwise stability in many-to-many matching

The strongly pairwise stable (stable*) matchings of Echenique and Oviedo, for the markets,
matchings and fix-point set of `ManyToMany`. A firm and a nonempty set of workers block* a
matching when the firm would hire all of them and each of them would add the firm; a matching is
stable* when it is individually rational and no such pair blocks* it.

## Main definitions

* `Matching.IsStrongPairwiseBlock`: the pair `(D, f)` blocks* the matching.
* `Matching.IsStronglyPairwiseStable`: the matching is stable*.

## Main results

* `fixPointSet_subset_stronglyPairwiseStable_subset_pairwiseStable`: `E(P) ⊆ S*(P) ⊆ S(P)`, for
  any preferences.
* `stronglyPairwiseStable_eq_fixPointSet`: `S*(P) = E(P)` when workers' preferences are
  substitutable.

## Implementation notes

The proofs are those of Lemmas 11.2, 11.5 and 11.6 of the source. The source's proof of
Lemma 11.5 also mentions blocks by a worker and a set of firms, which its Definition 4.7 does not
define; the definitions here follow Definition 4.7.

## References

* F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
  Theoretical Economics 1 (2006), 233–273 (the published version, open access, the version read).
-/

@[expose] public section

set_option autoImplicit false

open Finset MathlibExt.Order

namespace MathlibExt.GameTheory.ManyToManyMatching

variable {W F : Type*} [DecidableEq W] [DecidableEq F] (m : Market W F)

namespace Matching

/-- **Strong pairwise block.** In a many-to-many matching market with workers $W$, firms $F$ and
strict preferences $P$, where $A \mathrel{P(s)} B$ says that agent $s$ prefers the set of partners
$A$ to $B$ and $\mathrm{Ch}(S, P(s))$ is the most preferred subset of $S$, a pair $(D, f)$ of a
nonempty finite set $D \subseteq W$ of workers and a firm $f$ blocks* a matching $\mu$ if
$D \cap \mu(f) = \emptyset$, $D \subseteq \mathrm{Ch}(\mu(f) \cup D, P(f))$, and
$f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$ for every $w \in D$. So $f$ would hire all of $D$,
possibly dropping some of its workers, and each worker of $D$ would add $f$, possibly dropping
some firms.

Source: introduced here, for the pairs that block* a matching in F. Echenique and J. Oviedo, *A
theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273,
Section 4.5 on p. 243 (the published version, open access, the version read), which are stated
there for finite sets of workers and firms with strict preferences over sets of partners. -/
def IsStrongPairwiseBlock (μ : Matching W F) (D : Finset W) (f : F) : Prop :=
  D.Nonempty ∧ Disjoint D (μ.workers f) ∧ D ⊆ choice (m.prefF f) (μ.workers f ∪ D) ∧
    ∀ w ∈ D, f ∈ choice (m.prefW w) (insert f (μ.firms w))

/-- **Strongly pairwise stable many-to-many matchings.** In a many-to-many matching market with
workers $W$, firms $F$ and strict preferences $P$, where $A \mathrel{P(s)} B$ says that agent $s$
prefers the set of partners $A$ to $B$ and $\mathrm{Ch}(S, P(s))$ is the most preferred subset of
$S$, a pair $(D, f)$ of a nonempty finite set $D \subseteq W$ of workers and a firm $f$ blocks* a
matching $\mu$ if $D \cap \mu(f) = \emptyset$, $D \subseteq \mathrm{Ch}(\mu(f) \cup D, P(f))$, and
$f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$ for every $w \in D$. A matching $\mu$ is stable* if it
is individually rational, $\mu(s) = \mathrm{Ch}(\mu(s), P(s))$ for every agent $s$, and no pair
blocks* it. Write $S^*(P)$ for the set of stable* matchings and $S(P)$ for the set of pairwise
stable matchings, the individually rational matchings with no pair $(w, f)$ such that
$w \notin \mu(f)$, $w \in \mathrm{Ch}(\mu(f) \cup \{w\}, P(f))$ and
$f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$.

Source: introduced here, for the stable* matchings of F. Echenique and J. Oviedo, *A theory of
stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273,
Section 4.5, Definition 4.7 on p. 243 (the published version, open access, the version read),
which are stated there for finite sets of workers and firms with strict preferences over sets of
partners. -/
def IsStronglyPairwiseStable (μ : Matching W F) : Prop :=
  μ.IsIndividuallyRational m ∧ ∀ (D : Finset W) (f : F), ¬ μ.IsStrongPairwiseBlock m D f

end Matching

-- A strongly pairwise stable matching is pairwise stable: a pairwise block `(w, f)` gives the pair
-- `({w}, f)`, which blocks*.
private theorem isPairwiseStable_of_isStronglyPairwiseStable {μ : Matching W F}
    (h : μ.IsStronglyPairwiseStable m) : μ.IsPairwiseStable m := by
  refine ⟨h.1, fun w f ⟨hw, hwC, hfC⟩ =>
    h.2 {w} f ⟨singleton_nonempty w, disjoint_singleton_left.mpr hw, ?_, ?_⟩⟩
  · rw [singleton_subset_iff, union_comm, ← insert_eq]
    exact hwC
  · intro v hv
    rw [mem_singleton.mp hv]
    exact hfC

section FixedPoint

variable [Fintype W] [Fintype F]

-- At a fixed point, each firm's workers are its choice from the workers willing to add it.
private theorem workers_eq_of_mem_fixPointSet {μ : Matching W F}
    (hμ : μ.toPreMatching ∈ m.fixPointSet) (f : F) :
    μ.workers f = choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) :=
  (congrArg (fun ν => ν.workers f)
    (show m.operator μ.toPreMatching = μ.toPreMatching from hμ)).symm

-- In an individually rational matching, a firm's workers are all willing to add it.
omit [DecidableEq W] [Fintype F] in
private theorem workers_subset_willingWorkers {μ : Matching W F}
    (hμ : μ.IsIndividuallyRational m) (f : F) :
    μ.workers f ⊆ m.willingWorkers μ.toPreMatching f := by
  intro w hw
  refine mem_filter.mpr ⟨mem_univ w, ?_⟩
  have hf : f ∈ μ.firms w := (μ.mem_firms_iff w f).mpr hw
  change f ∈ choice (m.prefW w) (insert f (μ.firms w))
  rw [insert_eq_of_mem hf, hμ.1 w]
  exact hf

-- In an individually rational matching, a worker's firms are all willing to hire it.
omit [DecidableEq F] [Fintype W] in
private theorem firms_subset_willingFirms {μ : Matching W F} (hμ : μ.IsIndividuallyRational m)
    (w : W) : μ.firms w ⊆ m.willingFirms μ.toPreMatching w := by
  intro f hf
  refine mem_filter.mpr ⟨mem_univ f, ?_⟩
  have hw : w ∈ μ.workers f := (μ.mem_firms_iff w f).mp hf
  change w ∈ choice (m.prefF f) (insert w (μ.workers f))
  rw [insert_eq_of_mem hw, hμ.2 f]
  exact hw

-- A fixed point is strongly pairwise stable: a pair `(D, f)` that blocks* it has
-- `μ(f) ∪ D ⊆ U(f, μ)`, so `f` chooses `μ(f)` from `μ(f) ∪ D`.
private theorem isStronglyPairwiseStable_of_mem_fixPointSet {μ : Matching W F}
    (hμ : μ.toPreMatching ∈ m.fixPointSet) (hIR : μ.IsIndividuallyRational m) :
    μ.IsStronglyPairwiseStable m := by
  refine ⟨hIR, fun D f ⟨hne, hdisj, hsub, hD⟩ => ?_⟩
  have hU : μ.workers f ∪ D ⊆ m.willingWorkers μ.toPreMatching f :=
    union_subset (workers_subset_willingWorkers m hIR f)
      fun w hw => mem_filter.mpr ⟨mem_univ w, hD w hw⟩
  have hch := choice_eq_of_subset (m.prefF f)
    (by rw [← workers_eq_of_mem_fixPointSet m hμ f]; exact subset_union_left) hU
  rw [← workers_eq_of_mem_fixPointSet m hμ f] at hch
  obtain ⟨w, hw⟩ := hne
  have h := hsub hw
  rw [hch] at h
  exact disjoint_left.mp hdisj hw h

-- With substitutable workers, a strongly pairwise stable matching is a fixed point.
private theorem mem_fixPointSet_of_isStronglyPairwiseStable
    (hW : ∀ w, IsSubstitutable (m.prefW w)) {μ : Matching W F}
    (h : μ.IsStronglyPairwiseStable m) : μ.toPreMatching ∈ m.fixPointSet := by
  obtain ⟨hIR, hblock⟩ := h
  -- Each firm chooses its workers: otherwise its new choices `B` and the firm block*.
  have hF : ∀ f, choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) = μ.workers f := by
    intro f
    have hμU := workers_subset_willingWorkers m hIR f
    by_contra hne
    have hB : (choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) \ μ.workers f).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
      intro hsub
      have h1 := choice_eq_of_subset (m.prefF f) hsub hμU
      rw [hIR.2 f] at h1
      exact hne h1.symm
    refine hblock _ f ⟨hB, sdiff_disjoint, ?_, fun w hw => ?_⟩
    · have hsubU : μ.workers f ∪ (choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) \
          μ.workers f) ⊆ m.willingWorkers μ.toPreMatching f :=
        union_subset hμU (sdiff_subset.trans (choice_subset _ _))
      have hCsub : choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) ⊆ μ.workers f ∪
          (choice (m.prefF f) (m.willingWorkers μ.toPreMatching f) \ μ.workers f) := by
        rw [union_sdiff_self_eq_union]
        exact subset_union_right
      rw [choice_eq_of_subset (m.prefF f) hCsub hsubU]
      exact sdiff_subset
    · exact (mem_filter.mp (choice_subset _ _ (mem_sdiff.mp hw).1)).2
  -- Each worker chooses its firms: otherwise a new choice `f` and `{w}` block*.
  have hWk : ∀ w, choice (m.prefW w) (m.willingFirms μ.toPreMatching w) = μ.firms w := by
    intro w
    have hμV := firms_subset_willingFirms m hIR w
    by_contra hne
    have hnot : ¬ choice (m.prefW w) (m.willingFirms μ.toPreMatching w) ⊆ μ.firms w := by
      intro hsub
      have h1 := choice_eq_of_subset (m.prefW w) hsub hμV
      rw [hIR.1 w] at h1
      exact hne h1.symm
    obtain ⟨f, hfG, hfμ⟩ := not_subset.mp hnot
    have hfV : f ∈ m.willingFirms μ.toPreMatching w := choice_subset _ _ hfG
    have hwC : w ∈ choice (m.prefF f) (insert w (μ.workers f)) := (mem_filter.mp hfV).2
    have hwμ : w ∉ μ.workers f := fun h => hfμ ((μ.mem_firms_iff w f).mpr h)
    have hfC : f ∈ choice (m.prefW w) (insert f (μ.firms w)) :=
      hW w (μ.firms w) _ hμV f (by rw [insert_eq_of_mem hfV]; exact hfG)
    refine hblock {w} f ⟨singleton_nonempty w, disjoint_singleton_left.mpr hwμ, ?_, ?_⟩
    · rw [singleton_subset_iff, union_comm, ← insert_eq]
      exact hwC
    · intro v hv
      rw [mem_singleton.mp hv]
      exact hfC
  change PreMatching.mk (fun f => choice (m.prefF f) (m.willingWorkers μ.toPreMatching f))
      (fun w => choice (m.prefW w) (m.willingFirms μ.toPreMatching w)) =
    PreMatching.mk μ.workers μ.firms
  rw [PreMatching.mk.injEq]
  exact ⟨funext hF, funext hWk⟩

/-- **Fixed points are strongly pairwise stable, and strong pairwise stability implies pairwise
stability.** In a many-to-many matching market with a finite set $W$ of workers, a finite set $F$
of firms and strict preferences $P$, where $A \mathrel{P(s)} B$ says that agent $s$ prefers the set
of partners $A$ to $B$ and $\mathrm{Ch}(S, P(s))$ is the most preferred subset of $S$, let
$\mathcal E(P)$ be the fix-point set of the operator $T$ on pre-matchings, where a pre-matching
$\nu$ gives each firm $f$ a set $\nu(f)$ of workers and each worker $w$ a set $\nu(w)$ of firms,
with no consistency asked: $(T\nu)(f) = \mathrm{Ch}(U(f, \nu), P(f))$ and
$(T\nu)(w) = \mathrm{Ch}(V(w, \nu), P(w))$, where $U(f, \nu)$ is the set of workers $w$ with
$f \in \mathrm{Ch}(\nu(w) \cup \{f\}, P(w))$ and $V(w, \nu)$ the set of firms $f$ with
$w \in \mathrm{Ch}(\nu(f) \cup \{w\}, P(f))$; a matching $\mu$ is read as the pre-matching of its
sets of partners. A matching $\mu$ is individually rational if
$\mu(s) = \mathrm{Ch}(\mu(s), P(s))$ for every agent $s$. A pair $(D, f)$ of a nonempty set
$D \subseteq W$ and a firm $f$ blocks* $\mu$ if $D \cap \mu(f) = \emptyset$,
$D \subseteq \mathrm{Ch}(\mu(f) \cup D, P(f))$ and $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$ for
every $w \in D$, and a pair $(w, f)$ with $w \notin \mu(f)$ is a pairwise block of $\mu$ if
$w \in \mathrm{Ch}(\mu(f) \cup \{w\}, P(f))$ and $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$. Let
$S^*(P)$ be the set of stable* matchings, the individually rational matchings that no pair
blocks*, and $S(P)$ the set of pairwise stable matchings, the individually rational matchings with
no pairwise block. Then, for arbitrary strict preferences,

$$\mathcal E(P) \subseteq S^*(P) \subseteq S(P).$$

Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
Theoretical Economics 1 (2006), 233–273, Section 6.1, the first statement of Theorem 6.1 on
p. 245, and Section 11, Lemmas 11.2 and 11.5 with their proofs on pp. 257–259 (the published
version, open access, the version read), which are stated there for finite sets of workers and
firms with strict preferences over sets of partners. -/
theorem fixPointSet_subset_stronglyPairwiseStable_subset_pairwiseStable :
    m.fixPointSet ⊆ Matching.toPreMatching '' {μ : Matching W F | μ.IsStronglyPairwiseStable m} ∧
      Matching.toPreMatching '' {μ : Matching W F | μ.IsStronglyPairwiseStable m} ⊆
        Matching.toPreMatching '' {μ : Matching W F | μ.IsPairwiseStable m} := by
  refine ⟨fun ν hν => ?_, ?_⟩
  · obtain ⟨μ, rfl, hIR⟩ := m.exists_matching_of_mem_fixPointSet hν
    exact ⟨μ, isStronglyPairwiseStable_of_mem_fixPointSet m hν hIR, rfl⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨μ, isPairwiseStable_of_isStronglyPairwiseStable m hμ, rfl⟩

/-- **With substitutable workers, strongly pairwise stable matchings are fixed points.** In a
many-to-many matching market with a finite set $W$ of workers, a finite set $F$ of firms and
strict preferences $P$, where $A \mathrel{P(s)} B$ says that agent $s$ prefers the set of partners
$A$ to $B$ and $\mathrm{Ch}(S, P(s))$ is the most preferred subset of $S$, suppose that every
worker's preference is substitutable: $b \in \mathrm{Ch}(S' \cup \{b\}, P(w))$ implies
$b \in \mathrm{Ch}(S \cup \{b\}, P(w))$ whenever $S \subseteq S'$. Firms' preferences are
arbitrary. Let $\mathcal E(P)$ be the fix-point set of the operator $T$ on pre-matchings, where a
pre-matching $\nu$ gives each firm $f$ a set $\nu(f)$ of workers and each worker $w$ a set
$\nu(w)$ of firms, with no consistency asked: $(T\nu)(f) = \mathrm{Ch}(U(f, \nu), P(f))$ and
$(T\nu)(w) = \mathrm{Ch}(V(w, \nu), P(w))$, where $U(f, \nu)$ is the set of workers $w$ with
$f \in \mathrm{Ch}(\nu(w) \cup \{f\}, P(w))$ and $V(w, \nu)$ the set of firms $f$ with
$w \in \mathrm{Ch}(\nu(f) \cup \{w\}, P(f))$; a matching $\mu$ is read as the pre-matching of its
sets of partners. A matching $\mu$ is individually rational if
$\mu(s) = \mathrm{Ch}(\mu(s), P(s))$ for every agent $s$, and a pair $(D, f)$ of a nonempty set
$D \subseteq W$ and a firm $f$ blocks* $\mu$ if $D \cap \mu(f) = \emptyset$,
$D \subseteq \mathrm{Ch}(\mu(f) \cup D, P(f))$ and $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$ for
every $w \in D$. Let $S^*(P)$ be the set of stable* matchings, the individually rational matchings
that no pair blocks*. Then

$$S^*(P) = \mathcal E(P).$$

Source: F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
Theoretical Economics 1 (2006), 233–273, Section 6.1, the first part of Theorem 6.1(i) on p. 245,
and Section 11, Lemma 11.6 and its proof on pp. 260–261 (the published version, open access, the
version read), which are stated there for finite sets of workers and firms with strict
preferences over sets of partners. -/
theorem stronglyPairwiseStable_eq_fixPointSet (hW : ∀ w, IsSubstitutable (m.prefW w)) :
    Matching.toPreMatching '' {μ : Matching W F | μ.IsStronglyPairwiseStable m} =
      m.fixPointSet :=
  Set.Subset.antisymm
    (by
      rintro _ ⟨μ, hμ, rfl⟩
      exact mem_fixPointSet_of_isStronglyPairwiseStable m hW hμ)
    (fixPointSet_subset_stronglyPairwiseStable_subset_pairwiseStable m).1

end FixedPoint

end MathlibExt.GameTheory.ManyToManyMatching
