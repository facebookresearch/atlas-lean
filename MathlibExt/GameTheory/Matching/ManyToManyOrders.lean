/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Matching.ManyToMany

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
  `A = choice P (A ∪ D)`, with the strict version `BlairStrictPref`. The weak preference `R(a)` is
  the helper `WeakPref P A D`, `A = D` or `P.lt A D`, and `betterOf` and `worseOf` pick the better
  or the worse of two sets.
* The order `≤_{B,W}`, Blair's order with the roles of firms and workers exchanged, is the helper
  `Market.BlairLEW`; `Market.blairLEW_iff` shows that it is the reverse of `≤_B`.
* Public helpers: `WeakPref`, `BlairWeakPref`, `BlairStrictPref`, `betterOf`, `worseOf`,
  `Market.BlairLEW`, `Market.prefJoin` and `Market.prefMeet`, with their lemmas.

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

-- Helper: the weak preference `R(a)`: `A R D` when `A = D` or `A` is preferred to `D`.
@[nolint docBlame]
def WeakPref (P : StrictTotalOrder (Finset α)) (A D : Finset α) : Prop :=
  A = D ∨ P.lt A D

-- Helper: of two sets, the one weakly preferred, `A` if `A R D` and `D` otherwise.
@[nolint docBlame]
noncomputable def betterOf (P : StrictTotalOrder (Finset α)) (A D : Finset α) : Finset α := by
  classical exact if WeakPref P A D then A else D

-- Helper: of two sets, the other one, `D` if `A R D` and `A` otherwise.
@[nolint docBlame]
noncomputable def worseOf (P : StrictTotalOrder (Finset α)) (A D : Finset α) : Finset α := by
  classical exact if WeakPref P A D then D else A

variable {P : StrictTotalOrder (Finset α)} {A B C D : Finset α}

theorem WeakPref.refl (P : StrictTotalOrder (Finset α)) (A : Finset α) : WeakPref P A A :=
  Or.inl rfl

theorem WeakPref.trans (h₁ : WeakPref P A B) (h₂ : WeakPref P B C) : WeakPref P A C := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inr (P.trans h₁ h₂)

theorem WeakPref.antisymm (h₁ : WeakPref P A B) (h₂ : WeakPref P B A) : A = B := by
  rcases h₁ with h₁ | h₁
  · exact h₁
  · rcases h₂ with h₂ | h₂
    · exact h₂.symm
    · exact absurd (P.trans h₁ h₂) (P.irrefl A)

theorem WeakPref.total (P : StrictTotalOrder (Finset α)) (A D : Finset α) :
    WeakPref P A D ∨ WeakPref P D A := by
  by_cases h : A = D
  · exact Or.inl (Or.inl h)
  · rcases P.total h with h' | h'
    · exact Or.inl (Or.inr h')
    · exact Or.inr (Or.inr h')

-- Not weakly preferring `A` to `D` means weakly preferring `D` to `A`.
theorem WeakPref.of_not (h : ¬ WeakPref P A D) : WeakPref P D A :=
  (WeakPref.total P A D).resolve_left h

theorem betterOf_eq_or (P : StrictTotalOrder (Finset α)) (A D : Finset α) :
    betterOf P A D = A ∨ betterOf P A D = D := by
  unfold betterOf
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem worseOf_eq_or (P : StrictTotalOrder (Finset α)) (A D : Finset α) :
    worseOf P A D = A ∨ worseOf P A D = D := by
  unfold worseOf
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem weakPref_betterOf_left : WeakPref P (betterOf P A D) A := by
  unfold betterOf
  split_ifs with h
  · exact WeakPref.refl P A
  · exact WeakPref.of_not h

theorem weakPref_betterOf_right : WeakPref P (betterOf P A D) D := by
  unfold betterOf
  split_ifs with h
  · exact h
  · exact WeakPref.refl P D

theorem weakPref_betterOf (hA : WeakPref P C A) (hD : WeakPref P C D) :
    WeakPref P C (betterOf P A D) := by
  rcases betterOf_eq_or P A D with h | h <;> rw [h]
  · exact hA
  · exact hD

theorem weakPref_worseOf_left : WeakPref P A (worseOf P A D) := by
  unfold worseOf
  split_ifs with h
  · exact h
  · exact WeakPref.refl P A

theorem weakPref_worseOf_right : WeakPref P D (worseOf P A D) := by
  unfold worseOf
  split_ifs with h
  · exact WeakPref.refl P D
  · exact WeakPref.of_not h

theorem worseOf_weakPref (hA : WeakPref P A C) (hD : WeakPref P D C) :
    WeakPref P (worseOf P A D) C := by
  rcases worseOf_eq_or P A D with h | h <;> rw [h]
  · exact hA
  · exact hD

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
  · exact Or.inl h
  · exact Or.inr h.lt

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
(pp. 250–251), with the relation $R^B$ of Section 4.4 (p. 243), which are stated there for the
subsets of a finite set of partners. -/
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
p. 240), for the subsets of a finite set of partners; the source has no name for the condition on
pre-matchings. -/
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
which is stated there for the subsets of a finite set of partners. -/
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
which is stated there for the subsets of a finite set of partners. -/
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
open access, the version read), Section 9.2 (p. 251), which states, for the subsets of a finite
set of partners, that the pre-matchings ordered by $\le_F$ form a lattice with these operations,
by Remark 9.1 on products of lattices. -/
theorem prefLE_lattice :
    ((∀ ν, m.PrefLE ν ν) ∧ (∀ ν₁ ν₂ ν₃, m.PrefLE ν₁ ν₂ → m.PrefLE ν₂ ν₃ → m.PrefLE ν₁ ν₃) ∧
      ∀ ν ν', m.PrefLE ν ν' → m.PrefLE ν' ν → ν = ν') ∧
    (∀ ν ν', m.PrefLE ν (m.prefJoin ν ν') ∧ m.PrefLE ν' (m.prefJoin ν ν') ∧
      ∀ ρ, m.PrefLE ν ρ → m.PrefLE ν' ρ → m.PrefLE (m.prefJoin ν ν') ρ) ∧
    ∀ ν ν', m.PrefLE (m.prefMeet ν ν') ν ∧ m.PrefLE (m.prefMeet ν ν') ν' ∧
      ∀ ρ, m.PrefLE ρ ν → m.PrefLE ρ ν' → m.PrefLE ρ (m.prefMeet ν ν') := by
  refine ⟨⟨fun ν => ⟨fun f => WeakPref.refl _ _, fun w => WeakPref.refl _ _⟩,
    fun ν₁ ν₂ ν₃ h₁ h₂ => ⟨fun f => (h₂.1 f).trans (h₁.1 f), fun w => (h₁.2 w).trans (h₂.2 w)⟩,
    fun ν ν' h h' => ?_⟩, fun ν ν' => ⟨⟨fun f => weakPref_betterOf_left,
      fun w => weakPref_worseOf_left⟩, ⟨fun f => weakPref_betterOf_right,
      fun w => weakPref_worseOf_right⟩, fun ρ h h' => ⟨fun f => weakPref_betterOf (h.1 f) (h'.1 f),
      fun w => worseOf_weakPref (h.2 w) (h'.2 w)⟩⟩, fun ν ν' => ⟨⟨fun f => weakPref_worseOf_left,
      fun w => weakPref_betterOf_left⟩, ⟨fun f => weakPref_worseOf_right,
      fun w => weakPref_betterOf_right⟩, fun ρ h h' => ⟨fun f => worseOf_weakPref (h.1 f) (h'.1 f),
      fun w => weakPref_betterOf (h.2 w) (h'.2 w)⟩⟩⟩
  obtain ⟨wν, fν⟩ := ν
  obtain ⟨wν', fν'⟩ := ν'
  simp only [PreMatching.mk.injEq]
  exact ⟨funext fun f => (h'.1 f).antisymm (h.1 f), funext fun w => (h.2 w).antisymm (h'.2 w)⟩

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
open access, the version read), Section 9.2 (p. 251), which states it, for the subsets of a
finite set of partners, as Blair's order being coarser than the preference order. -/
theorem prefLE_of_blairLE [DecidableEq W] [DecidableEq F] {ν' ν : PreMatching W F}
    (h : m.BlairLE ν' ν) : m.PrefLE ν' ν :=
  ⟨fun f => (h.1 f).weakPref, fun w => (h.2 w).weakPref⟩

end Market

end MathlibExt.GameTheory.ManyToManyMatching
