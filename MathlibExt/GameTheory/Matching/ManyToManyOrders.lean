/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Matching.ManyToMany
public import Mathlib.Order.RelClasses

/-!
# Blair's order and the preference order on many-to-many pre-matchings

Echenique and Oviedo order the pre-matchings of a many-to-many matching market in two ways, so
that moving up makes every firm weakly better off and every worker weakly worse off. In Blair's
order, an agent is better off with a set `A` of partners than with `D` when it would keep exactly
`A` if `D` were also available, `A = Ch(A ∪ D, P(a))`; in the preference order, when it weakly
prefers `A` to `D`. This file defines both orders and the choice-closed and acceptable
pre-matchings. It shows that the preference order is a lattice whose join and meet give each agent
the better or the worse of its two sets, and that Blair's order refines the preference order.

## Main definitions

* `Market.BlairLE`: Blair's order `ν' ≤_B ν` on pre-matchings.
* `Market.IsChoiceClosed`: choice-closed pre-matchings.
* `Market.PrefLE`: the preference order `ν' ≤ ν` on pre-matchings.
* `Market.IsAcceptable`: acceptable pre-matchings.

## Main results

* `Market.prefLE_lattice`: the preference order is a partial order in which `Market.prefJoin` and
  `Market.prefMeet` are the least upper bound and the greatest lower bound.
* `Market.prefLE_of_blairLE`: Blair's order refines the preference order.

## Implementation notes

* Preferences are those of `Market`, strict total orders on the finite sets of partners, and a
  pre-matching (`PreMatching`) gives each agent a finite set of partners.
* The relation behind Blair's order is the helper `BlairWeakPref P A D`, `A = D` or
  `A = choice P (A ∪ D)`, with the strict version `BlairStrictPref`.
* A strict preference `P` over sets is a linear order `prefOrder P`, Mathlib's `linearOrderOfSTO`,
  in which `A < D` when `P` prefers `A` to `D`. It is used as a local instance, since `Finset` has
  its own order, as `SlotSpecificPriorities.linearOrderOf` does. The weak preference `R(a)` is its
  `≤`, the helper `WeakPref` (`A = D` or `P.lt A D`, `weakPref_iff`), and the better and the worse
  of two sets are its `min` and `max`, the helpers `betterOf` and `worseOf`; their properties are
  Mathlib's lemmas about `≤`, `min` and `max`.
* The order `≤_{B,W}`, Blair's order with the roles of firms and workers exchanged, is the helper
  `Market.BlairLEW`; `Market.blairLEW_iff` shows that it is the reverse of `≤_B`.
* Blair's relation is reflexive and antisymmetric, but it need not be transitive without
  substitutable preferences (the tests give an example), so nothing here calls `≤_B` a partial
  order.
* Public helpers: `prefOrder`, `WeakPref`, `betterOf`, `worseOf`, `BlairWeakPref`,
  `BlairStrictPref`, `Market.BlairLEW`, `Market.prefJoin` and `Market.prefMeet`, with their lemmas.

## References

* F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
  Theoretical Economics 1 (2006), 233–273 (the published version, open access, the version read),
  Section 4.4 (p. 243), Section 9.2 (pp. 250–251) and Section 14 (p. 268).
* C. Blair, *The lattice structure of the set of stable matchings with multiple partners*,
  Mathematics of Operations Research 13 (1988), 619–628 (not read), to which the source credits
  Blair's order.
-/

@[expose] public section

set_option autoImplicit false

open Finset MathlibExt.Order

namespace MathlibExt.GameTheory.ManyToManyMatching

/-! ### Relations between sets of partners -/

section Relations

variable {α : Type*}

-- Helper: the linear order of a strict preference `P` over sets, in which `A < D` when `P`
-- prefers `A` to `D`: Mathlib's `linearOrderOfSTO`, used as a local instance. It has the body of
-- `SlotSpecificPriorities.linearOrderOf`, which is not imported here, as its module brings in the
-- model of matching with slot-specific priorities.
@[nolint docBlame]
noncomputable abbrev prefOrder (P : StrictTotalOrder (Finset α)) : LinearOrder (Finset α) :=
  haveI := Classical.decRel P.lt
  linearOrderOfSTO P.lt

-- Helper: the weak preference `R(a)`, the `≤` of `prefOrder P`: `A R D` when `A = D` or `A` is
-- preferred to `D`.
@[nolint docBlame]
def WeakPref (P : StrictTotalOrder (Finset α)) (A D : Finset α) : Prop :=
  @LE.le (Finset α) (prefOrder P).toLE A D

-- Helper: of two sets, the one weakly preferred, the `min` of `prefOrder P`: `A` if `A R D` and `D`
-- otherwise.
@[nolint docBlame]
noncomputable def betterOf (P : StrictTotalOrder (Finset α)) (A D : Finset α) : Finset α :=
  @min (Finset α) (prefOrder P).toMin A D

-- Helper: of two sets, the other one, the `max` of `prefOrder P`: `D` if `A R D` and `A` otherwise.
@[nolint docBlame]
noncomputable def worseOf (P : StrictTotalOrder (Finset α)) (A D : Finset α) : Finset α :=
  @max (Finset α) (prefOrder P).toMax A D

variable {P : StrictTotalOrder (Finset α)} {A D : Finset α}

-- The weak preference is equality or strict preference.
theorem weakPref_iff : WeakPref P A D ↔ A = D ∨ P.lt A D :=
  Iff.rfl

variable [DecidableEq α]

-- Helper: Blair's relation `A ⪰ᴮ D`: `A = D`, or the agent would keep exactly `A` from `A ∪ D`.
@[nolint docBlame]
def BlairWeakPref (P : StrictTotalOrder (Finset α)) (A D : Finset α) : Prop :=
  A = D ∨ A = choice P (A ∪ D)

-- Helper: the strict version `A ≻ᴮ D`: `A ≠ D`, and the agent would keep exactly `A` from
-- `A ∪ D`.
@[nolint docBlame]
def BlairStrictPref (P : StrictTotalOrder (Finset α)) (A D : Finset α) : Prop :=
  A ≠ D ∧ A = choice P (A ∪ D)

theorem BlairWeakPref.refl (P : StrictTotalOrder (Finset α)) (A : Finset α) :
    BlairWeakPref P A A :=
  Or.inl rfl

-- Blair's relation is the strict version or equality.
theorem blairWeakPref_iff : BlairWeakPref P A D ↔ A = D ∨ BlairStrictPref P A D := by
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hAD : A = D
      · exact Or.inl hAD
      · exact Or.inr ⟨hAD, h⟩
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr h.2

theorem BlairWeakPref.antisymm (h₁ : BlairWeakPref P A D) (h₂ : BlairWeakPref P D A) : A = D := by
  rcases h₁ with h₁ | h₁
  · exact h₁
  · rcases h₂ with h₂ | h₂
    · exact h₂.symm
    · rw [union_comm] at h₂
      exact h₁.trans h₂.symm

-- A set that the agent would keep from `A ∪ D` is preferred to `D`, unless it is `D`.
theorem BlairStrictPref.lt (h : BlairStrictPref P A D) : P.lt A D := by
  have hD : D ≠ choice P (A ∪ D) := fun h' => h.1 (h.2.trans h'.symm)
  have := (choice_spec P (A ∪ D)).2 D subset_union_right hD
  rwa [← h.2] at this

-- Blair's relation implies the weak preference.
theorem BlairWeakPref.weakPref (h : BlairWeakPref P A D) : WeakPref P A D := by
  rcases blairWeakPref_iff.mp h with h | h
  · exact weakPref_iff.mpr (Or.inl h)
  · exact weakPref_iff.mpr (Or.inr h.lt)

end Relations

/-! ### Blair's order and choice-closed pre-matchings -/

namespace Market

variable {W F : Type*} (m : Market W F)

/-- **Blair's order on many-to-many pre-matchings.** Let $W$ be a set of workers and $F$ a set of
firms, where each agent $a$ has a strict preference $P(a)$ over the finite sets of its possible
partners, a strict total order. For an agent $a$ and finite sets $A, D$ of possible partners of
$a$, write $A \succeq^B_a D$ if $A = D$ or $A = \mathrm{Ch}(A \cup D, P(a))$, the most preferred
subset of $A \cup D$: $a$ would keep exactly $A$ if $D$ were also available. For pre-matchings
$\nu$ and $\nu'$, each giving every firm $f$ a finite set of workers and every worker $w$ a finite
set of firms, $\nu' \le_B \nu$ if every firm has $\nu(f) \succeq^B_f \nu'(f)$ and every worker
has $\nu'(w) \succeq^B_w \nu(w)$.

Source: introduced here, for the order $\le^B_F$ on pre-matchings of F. Echenique and J. Oviedo,
*A theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273
(the published version, open access, the version read), Section 9.2, Definition 9.2
(pp. 250–251), with the relation $R^B$ of Section 4.4 (p. 243), which are stated there for finite
sets of workers and firms. -/
def BlairLE [DecidableEq W] [DecidableEq F] (ν' ν : PreMatching W F) : Prop :=
  (∀ f, BlairWeakPref (m.prefF f) (ν.workers f) (ν'.workers f)) ∧
    ∀ w, BlairWeakPref (m.prefW w) (ν'.firms w) (ν.firms w)

-- Helper: the order `≤_{B,W}`, Blair's order with the roles of firms and workers exchanged:
-- `ν' ≤_{B,W} ν` if every worker has `ν(w) ⪰ᴮ ν'(w)` and every firm has `ν'(f) ⪰ᴮ ν(f)`.
@[nolint docBlame]
def BlairLEW [DecidableEq W] [DecidableEq F] (ν' ν : PreMatching W F) : Prop :=
  (∀ w, BlairWeakPref (m.prefW w) (ν.firms w) (ν'.firms w)) ∧
    ∀ f, BlairWeakPref (m.prefF f) (ν'.workers f) (ν.workers f)

-- The order `≤_{B,W}` is the reverse of Blair's order.
theorem blairLEW_iff [DecidableEq W] [DecidableEq F] (ν' ν : PreMatching W F) :
    m.BlairLEW ν' ν ↔ m.BlairLE ν ν' :=
  and_comm

/-- **Choice-closed pre-matching.** Let $W$ be a set of workers and $F$ a set of firms, where each
agent $a$ has a strict preference $P(a)$ over the finite sets of its possible partners, a strict
total order. A finite set $A$ of possible partners of an agent $a$ is choice-closed for $a$ if
$\mathrm{Ch}(A, P(a)) = A$, where $\mathrm{Ch}(A, P(a))$ is the most preferred subset of $A$: $a$
would keep all of $A$. A pre-matching $\nu$, giving every firm $f$ a finite set of workers and
every worker $w$ a finite set of firms, is choice-closed if every agent's set is choice-closed
for that agent: $\mathrm{Ch}(\nu(f), P(f)) = \nu(f)$ for every firm $f$ and
$\mathrm{Ch}(\nu(w), P(w)) = \nu(w)$ for every worker $w$.

Source: introduced here, for the pre-matchings of F. Echenique and J. Oviedo, *A theory of
stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273 (the
published version, open access, the version read), where a matching $\mu$ is individually
rational if and only if $\mu(a) = \mathrm{Ch}(\mu(a), P(a))$ for every agent $a$ (Section 3.2,
p. 240), which is stated there for finite sets of workers and firms; the source has no name for the
condition on pre-matchings. -/
def IsChoiceClosed (ν : PreMatching W F) : Prop :=
  (∀ f, choice (m.prefF f) (ν.workers f) = ν.workers f) ∧
    ∀ w, choice (m.prefW w) (ν.firms w) = ν.firms w

/-! ### The preference order and acceptable pre-matchings -/

/-- **The preference order on many-to-many pre-matchings.** Let $W$ be a set of workers and $F$ a
set of firms, where each agent $a$ has a strict preference $P(a)$ over the finite sets of its
possible partners, a strict total order, with weak version $R(a)$: $A \mathrel{R(a)} D$ if $A = D$
or $A \mathrel{P(a)} D$. For pre-matchings $\nu$ and $\nu'$, each giving every firm $f$ a finite
set of workers and every worker $w$ a finite set of firms, $\nu' \le \nu$ if every firm has
$\nu(f) \mathrel{R(f)} \nu'(f)$ and every worker has $\nu'(w) \mathrel{R(w)} \nu(w)$.

Source: introduced here, for the order $\le_F$ on pre-matchings of F. Echenique and J. Oviedo,
*A theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273
(the published version, open access, the version read), Section 9.2, Definition 9.3 (p. 251),
which is stated there for finite sets of workers and firms. -/
def PrefLE (ν' ν : PreMatching W F) : Prop :=
  (∀ f, WeakPref (m.prefF f) (ν.workers f) (ν'.workers f)) ∧
    ∀ w, WeakPref (m.prefW w) (ν'.firms w) (ν.firms w)

-- Helper: the join of two pre-matchings, giving each firm the better and each worker the worse of
-- its two sets.
@[nolint docBlame]
noncomputable def prefJoin (ν ν' : PreMatching W F) : PreMatching W F where
  workers f := betterOf (m.prefF f) (ν.workers f) (ν'.workers f)
  firms w := worseOf (m.prefW w) (ν.firms w) (ν'.firms w)

-- Helper: the meet of two pre-matchings, giving each firm the worse and each worker the better of
-- its two sets.
@[nolint docBlame]
noncomputable def prefMeet (ν ν' : PreMatching W F) : PreMatching W F where
  workers f := worseOf (m.prefF f) (ν.workers f) (ν'.workers f)
  firms w := betterOf (m.prefW w) (ν.firms w) (ν'.firms w)

/-- **Acceptable pre-matching.** Let $W$ be a set of workers and $F$ a set of firms, where each
agent $a$ has a strict preference $P(a)$ over the finite sets of its possible partners, a strict
total order, with weak version $R(a)$: $A \mathrel{R(a)} D$ if $A = D$ or $A \mathrel{P(a)} D$. A
pre-matching $\nu$, giving every firm $f$ a finite set of workers and every worker $w$ a finite
set of firms, is acceptable if every agent weakly prefers its set to the empty set:
$\nu(f) \mathrel{R(f)} \emptyset$ for every firm $f$ and $\nu(w) \mathrel{R(w)} \emptyset$ for
every worker $w$.

Source: introduced here, for the set $V'$ of pre-matchings of F. Echenique and J. Oviedo, *A
theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273
(the published version, open access, the version read), Section 14, before Lemma 14.3 (p. 268),
which is stated there for finite sets of workers and firms. -/
def IsAcceptable (ν : PreMatching W F) : Prop :=
  (∀ f, WeakPref (m.prefF f) (ν.workers f) ∅) ∧ ∀ w, WeakPref (m.prefW w) (ν.firms w) ∅

/-- **The preference order on pre-matchings is a lattice.** Let $W$ be a set of workers and $F$ a
set of firms, where each agent $a$ has a strict preference $P(a)$ over the finite sets of its
possible partners, a strict total order, with weak version $R(a)$: $A \mathrel{R(a)} D$ if $A = D$
or $A \mathrel{P(a)} D$. On the pre-matchings, each giving every firm $f$ a finite set of workers
and every worker $w$ a finite set of firms, let $\nu' \le \nu$ if every firm has
$\nu(f) \mathrel{R(f)} \nu'(f)$ and every worker has $\nu'(w) \mathrel{R(w)} \nu(w)$. Let
$\nu \vee \nu'$ give each firm $f$ the better of its two sets, $\nu(f)$ if
$\nu(f) \mathrel{R(f)} \nu'(f)$ and $\nu'(f)$ otherwise, and each worker $w$ the worse,
$\nu'(w)$ if $\nu(w) \mathrel{R(w)} \nu'(w)$ and $\nu(w)$ otherwise; and let $\nu \wedge \nu'$ give
each firm $f$ the worse, $\nu'(f)$ if $\nu(f) \mathrel{R(f)} \nu'(f)$ and $\nu(f)$ otherwise, and
each worker $w$ the better, $\nu(w)$ if $\nu(w) \mathrel{R(w)} \nu'(w)$ and $\nu'(w)$ otherwise.
Then:

1. $\le$ is a partial order: reflexive, transitive and antisymmetric;
2. $\nu \vee \nu'$ is the least upper bound of $\nu$ and $\nu'$: $\nu \le \nu \vee \nu'$,
   $\nu' \le \nu \vee \nu'$, and $\nu \vee \nu' \le \rho$ for every pre-matching $\rho$ with
   $\nu \le \rho$ and $\nu' \le \rho$;
3. $\nu \wedge \nu'$ is the greatest lower bound of $\nu$ and $\nu'$: $\nu \wedge \nu' \le \nu$,
   $\nu \wedge \nu' \le \nu'$, and $\rho \le \nu \wedge \nu'$ for every pre-matching $\rho$ with
   $\rho \le \nu$ and $\rho \le \nu'$.

Source: derived here, for Remark 9.5 of F. Echenique and J. Oviedo, *A theory of stability in
many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273 (the published version,
open access, the version read), Section 9.2 (p. 251), which states, for finite sets of workers and
firms, that the pre-matchings ordered by $\le_F$ form a lattice with these operations, by
Remark 9.1 on products of lattices. -/
theorem prefLE_lattice :
    ((∀ ν, m.PrefLE ν ν) ∧ (∀ ν₁ ν₂ ν₃, m.PrefLE ν₁ ν₂ → m.PrefLE ν₂ ν₃ → m.PrefLE ν₁ ν₃) ∧
      ∀ ν ν', m.PrefLE ν ν' → m.PrefLE ν' ν → ν = ν') ∧
    (∀ ν ν', m.PrefLE ν (m.prefJoin ν ν') ∧ m.PrefLE ν' (m.prefJoin ν ν') ∧
      ∀ ρ, m.PrefLE ν ρ → m.PrefLE ν' ρ → m.PrefLE (m.prefJoin ν ν') ρ) ∧
    ∀ ν ν', m.PrefLE (m.prefMeet ν ν') ν ∧ m.PrefLE (m.prefMeet ν ν') ν' ∧
      ∀ ρ, m.PrefLE ρ ν → m.PrefLE ρ ν' → m.PrefLE ρ (m.prefMeet ν ν') := by
  refine ⟨⟨fun ν => ⟨fun f => ?_, fun w => ?_⟩, fun ν₁ ν₂ ν₃ h₁ h₂ => ⟨fun f => ?_, fun w => ?_⟩,
    fun ν ν' h h' => ?_⟩, fun ν ν' => ⟨⟨fun f => ?_, fun w => ?_⟩, ⟨fun f => ?_, fun w => ?_⟩,
    fun ρ h h' => ⟨fun f => ?_, fun w => ?_⟩⟩, fun ν ν' => ⟨⟨fun f => ?_, fun w => ?_⟩,
    ⟨fun f => ?_, fun w => ?_⟩, fun ρ h h' => ⟨fun f => ?_, fun w => ?_⟩⟩⟩
  -- the preference order: reflexive, transitive and antisymmetric
  · exact @le_refl _ (prefOrder (m.prefF f)).toPreorder _
  · exact @le_refl _ (prefOrder (m.prefW w)).toPreorder _
  · exact @le_trans _ (prefOrder (m.prefF f)).toPreorder _ _ _ (h₂.1 f) (h₁.1 f)
  · exact @le_trans _ (prefOrder (m.prefW w)).toPreorder _ _ _ (h₁.2 w) (h₂.2 w)
  · obtain ⟨wν, fν⟩ := ν
    obtain ⟨wν', fν'⟩ := ν'
    simp only [PreMatching.mk.injEq]
    exact ⟨funext fun f => @le_antisymm _ (prefOrder (m.prefF f)).toPartialOrder _ _ (h'.1 f)
      (h.1 f), funext fun w => @le_antisymm _ (prefOrder (m.prefW w)).toPartialOrder _ _ (h.2 w)
      (h'.2 w)⟩
  -- the join: each firm's better set and each worker's worse set
  · exact @min_le_left _ (prefOrder (m.prefF f)) _ _
  · exact @le_max_left _ (prefOrder (m.prefW w)) _ _
  · exact @min_le_right _ (prefOrder (m.prefF f)) _ _
  · exact @le_max_right _ (prefOrder (m.prefW w)) _ _
  · exact @le_min _ (prefOrder (m.prefF f)) _ _ _ (h.1 f) (h'.1 f)
  · exact @max_le _ (prefOrder (m.prefW w)) _ _ _ (h.2 w) (h'.2 w)
  -- the meet: each firm's worse set and each worker's better set
  · exact @le_max_left _ (prefOrder (m.prefF f)) _ _
  · exact @min_le_left _ (prefOrder (m.prefW w)) _ _
  · exact @le_max_right _ (prefOrder (m.prefF f)) _ _
  · exact @min_le_right _ (prefOrder (m.prefW w)) _ _
  · exact @max_le _ (prefOrder (m.prefF f)) _ _ _ (h.1 f) (h'.1 f)
  · exact @le_min _ (prefOrder (m.prefW w)) _ _ _ (h.2 w) (h'.2 w)

/-- **Blair's order refines the preference order.** Let $W$ be a set of workers and $F$ a set of
firms, where each agent $a$ has a strict preference $P(a)$ over the finite sets of its possible
partners, a strict total order, with weak version $R(a)$: $A \mathrel{R(a)} D$ if $A = D$ or
$A \mathrel{P(a)} D$. For finite sets $A, D$ of possible partners of $a$, write
$A \succeq^B_a D$ if $A = D$ or $A = \mathrm{Ch}(A \cup D, P(a))$, the most preferred subset of
$A \cup D$. Let $\nu$ and $\nu'$ be pre-matchings, each giving every firm $f$ a finite set of
workers and every worker $w$ a finite set of firms, with $\nu' \le_B \nu$ in Blair's order: every
firm has $\nu(f) \succeq^B_f \nu'(f)$ and every worker has $\nu'(w) \succeq^B_w \nu(w)$. Then
$\nu' \le \nu$ in the preference order: every firm has $\nu(f) \mathrel{R(f)} \nu'(f)$ and every
worker has $\nu'(w) \mathrel{R(w)} \nu(w)$.

Source: derived here, for Remark 9.4 of F. Echenique and J. Oviedo, *A theory of stability in
many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273 (the published version,
open access, the version read), Section 9.2 (p. 251), which states it, for finite sets of workers
and firms, as Blair's order being coarser than the preference order. -/
theorem prefLE_of_blairLE [DecidableEq W] [DecidableEq F] {ν' ν : PreMatching W F}
    (h : m.BlairLE ν' ν) : m.PrefLE ν' ν :=
  ⟨fun f => (h.1 f).weakPref, fun w => (h.2 w).weakPref⟩

end Market

end MathlibExt.GameTheory.ManyToManyMatching
