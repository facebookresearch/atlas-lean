/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.PlaceTransitionNet

/-!
# Siphons and traps of place/transition nets

For a set $S$ of places of a place/transition net, ${}^\bullet S$ is the set of transitions with
an output place in $S$ and $S^\bullet$ is the set of transitions with an input place in $S$. A
nonempty set $S$ of places is a siphon if ${}^\bullet S \subseteq S^\bullet$ and a trap if
$S^\bullet \subseteq {}^\bullet S$. A trap is marked at a marking if some place of the trap carries
a token.

These notions only ask which arcs are present, not what their weights are, so they are defined for
every place/transition net, whether or not every arc has weight one.

## Main definitions

* `Cslib.PlaceTransitionNet.IsSiphon`: siphons.
* `Cslib.PlaceTransitionNet.IsTrap`: traps.
* `Cslib.PlaceTransitionNet.IsMarkedTrap`: traps marked at a given marking.

## Main statements

* `Cslib.PlaceTransitionNet.isSiphon_sUnion` and `Cslib.PlaceTransitionNet.isTrap_sUnion`: the
  union of a nonempty family of siphons is a siphon, and the union of a nonempty family of traps
  is a trap; `IsSiphon.union` and `IsTrap.union` are the cases of two sets.
* `Cslib.PlaceTransitionNet.isSiphon_iff_preset_postset` and
  `Cslib.PlaceTransitionNet.isTrap_iff_preset_postset`: the two definitions restated with the
  presets and postsets of single places, `PlaceTransitionNet.preset` and
  `PlaceTransitionNet.postset`.

## Implementation notes

${}^\bullet S$ and $S^\bullet$ are written out in the definitions as sets of transitions, through
the output and input weights of the net. A set of places is a `Set P`; since `P` is finite, so is
every set of places. The marking of `IsMarkedTrap` is an arbitrary marking, so the initial marking
of a `MarkedPlaceTransitionNet` is a special case. Each predicate is decidable when membership in
the set of places is.

## References

* [D. Angeli, P. De Leenheer and E. D. Sontag, *A Petri net approach to the study of persistence
  in chemical reaction networks* (§3, pp. 8–10, Definition 3.3)][angeli2006persistence]:
  siphons of the Petri net of a chemical reaction network.
* [M. Blondin, A. Finkel, C. Haase and S. Haddad, *Approaching the Coverability Problem
  Continuously* (§2, pp. 4–5, and §4.3, p. 11)][blondin2016coverability]: presets and
  postsets of sets of places, traps, and traps marked at a marking.
-/

@[expose] public section

namespace Cslib.PlaceTransitionNet

variable {P T : Type*} [Fintype P] [Fintype T] (N : PlaceTransitionNet P T)

/-- **Siphon of a place/transition net.** Let $N$ be a place/transition net with finite sets $P$
of places and $T$ of transitions, not both empty, and with natural-number arc weights $w(p, t)$
from a place $p$ to a transition $t$ and $w(t, p)$ from $t$ to $p$, where a weight is $0$ exactly
when there is no arc and any positive weight is allowed. For a set $S \subseteq P$ of places, let
${}^\bullet S$ be the set of transitions $t$ with $w(t, p) > 0$ for some $p \in S$ (the
transitions with an output place in $S$), and let $S^\bullet$ be the set of transitions $t$ with
$w(p, t) > 0$ for some $p \in S$ (the transitions with an input place in $S$). The set $S$ is a
siphon of $N$ if it is nonempty and ${}^\bullet S \subseteq S^\bullet$, that is, if every
transition with an output place in $S$ has an input place in $S$. The empty set is not a siphon.

Source: [D. Angeli, P. De Leenheer and E. D. Sontag, *A Petri net approach to the study of
persistence in chemical reaction networks* (§3, pp. 8–10, Definition 3.3)][angeli2006persistence],
which is stated there for the Petri net of a chemical reaction network, whose places are the
species and whose transitions are the reactions. -/
def IsSiphon (S : Set P) : Prop :=
  S.Nonempty ∧ {t | ∃ p ∈ S, 0 < N.output t p} ⊆ {t | ∃ p ∈ S, 0 < N.input p t}

/-- **Trap of a place/transition net.** Let $N$ be a place/transition net with finite sets $P$ of
places and $T$ of transitions, not both empty, and with natural-number arc weights $w(p, t)$ from
a place $p$ to a transition $t$ and $w(t, p)$ from $t$ to $p$, where a weight is $0$ exactly when
there is no arc and any positive weight is allowed. For a set $Q \subseteq P$ of places, let
$Q^\bullet$ be the set of transitions $t$ with $w(p, t) > 0$ for some $p \in Q$ (the transitions
with an input place in $Q$), and let ${}^\bullet Q$ be the set of transitions $t$ with
$w(t, p) > 0$ for some $p \in Q$ (the transitions with an output place in $Q$). The set $Q$ is a
trap of $N$ if it is nonempty and $Q^\bullet \subseteq {}^\bullet Q$, that is, if every
transition with an input place in $Q$ has an output place in $Q$. The empty set is not a trap.

Source: [M. Blondin, A. Finkel, C. Haase and S. Haddad, *Approaching the Coverability Problem
Continuously* (§2, pp. 4–5, and §4.3, p. 11)][blondin2016coverability]. -/
def IsTrap (Q : Set P) : Prop :=
  Q.Nonempty ∧ {t | ∃ p ∈ Q, 0 < N.input p t} ⊆ {t | ∃ p ∈ Q, 0 < N.output t p}

/-- **Marked trap of a place/transition net.** Let $N$ be a place/transition net with finite sets
$P$ of places and $T$ of transitions, not both empty, and with natural-number arc weights
$w(p, t)$ from a place $p$ to a transition $t$ and $w(t, p)$ from $t$ to $p$, where a weight is
$0$ exactly when there is no arc. Let $M$ be a marking, which puts $M(p) \in \mathbb{N}$ tokens on
each place $p$. A set $Q \subseteq P$ of places is a trap of $N$ marked at $M$ if $Q$ is a trap
of $N$, that is, $Q$ is nonempty and every transition $t$ with $w(p, t) > 0$ for some $p \in Q$
has $w(t, q) > 0$ for some $q \in Q$, and if moreover $M(p) > 0$ for some $p \in Q$.

Source: [M. Blondin, A. Finkel, C. Haase and S. Haddad, *Approaching the Coverability Problem
Continuously* (§4.3, p. 11)][blondin2016coverability], where a trap $Q$ is marked at a marking
$m$ when $\sum_{p \in Q} m(p) > 0$. -/
def IsMarkedTrap (M : Marking P) (Q : Set P) : Prop :=
  N.IsTrap Q ∧ ∃ p ∈ Q, 0 < M p

-- With decidable membership in the set of places, the three predicates can be evaluated.
instance instDecidableIsSiphon (S : Set P) [DecidablePred (· ∈ S)] :
    Decidable (N.IsSiphon S) :=
  inferInstanceAs (Decidable ((∃ p, p ∈ S) ∧
    ∀ t, (∃ p ∈ S, 0 < N.output t p) → ∃ p ∈ S, 0 < N.input p t))

instance instDecidableIsTrap (Q : Set P) [DecidablePred (· ∈ Q)] : Decidable (N.IsTrap Q) :=
  inferInstanceAs (Decidable ((∃ p, p ∈ Q) ∧
    ∀ t, (∃ p ∈ Q, 0 < N.input p t) → ∃ p ∈ Q, 0 < N.output t p))

instance instDecidableIsMarkedTrap (M : Marking P) (Q : Set P) [DecidablePred (· ∈ Q)] :
    Decidable (N.IsMarkedTrap M Q) :=
  inferInstanceAs (Decidable (N.IsTrap Q ∧ ∃ p ∈ Q, 0 < M p))

variable {N}

theorem isSiphon_iff_preset_postset {S : Set P} :
    N.IsSiphon S ↔ S.Nonempty ∧ ∀ t : T, (∃ p ∈ S, .inr t ∈ N.preset (.inl p)) →
      ∃ p ∈ S, .inr t ∈ N.postset (.inl p) :=
  Iff.rfl

theorem isTrap_iff_preset_postset {Q : Set P} :
    N.IsTrap Q ↔ Q.Nonempty ∧ ∀ t : T, (∃ p ∈ Q, .inr t ∈ N.postset (.inl p)) →
      ∃ p ∈ Q, .inr t ∈ N.preset (.inl p) :=
  Iff.rfl

@[simp]
theorem not_isSiphon_empty : ¬N.IsSiphon ∅ := fun h => Set.not_nonempty_empty h.1

@[simp]
theorem not_isTrap_empty : ¬N.IsTrap ∅ := fun h => Set.not_nonempty_empty h.1

theorem isSiphon_sUnion {𝒮 : Set (Set P)} (h𝒮 : 𝒮.Nonempty) (h : ∀ S ∈ 𝒮, N.IsSiphon S) :
    N.IsSiphon (⋃₀ 𝒮) := by
  obtain ⟨S, hS⟩ := h𝒮
  obtain ⟨p, hp⟩ := (h S hS).1
  refine ⟨⟨p, Set.mem_sUnion.2 ⟨S, hS, hp⟩⟩, ?_⟩
  rintro t ⟨p, hp, hpt⟩
  obtain ⟨S', hS', hpS'⟩ := Set.mem_sUnion.1 hp
  obtain ⟨q, hq, hqt⟩ := (h S' hS').2 ⟨p, hpS', hpt⟩
  exact ⟨q, Set.mem_sUnion.2 ⟨S', hS', hq⟩, hqt⟩

theorem isTrap_sUnion {𝒬 : Set (Set P)} (h𝒬 : 𝒬.Nonempty) (h : ∀ Q ∈ 𝒬, N.IsTrap Q) :
    N.IsTrap (⋃₀ 𝒬) := by
  obtain ⟨Q, hQ⟩ := h𝒬
  obtain ⟨p, hp⟩ := (h Q hQ).1
  refine ⟨⟨p, Set.mem_sUnion.2 ⟨Q, hQ, hp⟩⟩, ?_⟩
  rintro t ⟨p, hp, hpt⟩
  obtain ⟨Q', hQ', hpQ'⟩ := Set.mem_sUnion.1 hp
  obtain ⟨q, hq, hqt⟩ := (h Q' hQ').2 ⟨p, hpQ', hpt⟩
  exact ⟨q, Set.mem_sUnion.2 ⟨Q', hQ', hq⟩, hqt⟩

theorem IsSiphon.union {S S' : Set P} (hS : N.IsSiphon S) (hS' : N.IsSiphon S') :
    N.IsSiphon (S ∪ S') := by
  refine ⟨hS.1.mono Set.subset_union_left, ?_⟩
  rintro t ⟨p, hp | hp, hpt⟩
  · obtain ⟨q, hq, hqt⟩ := hS.2 ⟨p, hp, hpt⟩
    exact ⟨q, Or.inl hq, hqt⟩
  · obtain ⟨q, hq, hqt⟩ := hS'.2 ⟨p, hp, hpt⟩
    exact ⟨q, Or.inr hq, hqt⟩

theorem IsTrap.union {Q Q' : Set P} (hQ : N.IsTrap Q) (hQ' : N.IsTrap Q') :
    N.IsTrap (Q ∪ Q') := by
  refine ⟨hQ.1.mono Set.subset_union_left, ?_⟩
  rintro t ⟨p, hp | hp, hpt⟩
  · obtain ⟨q, hq, hqt⟩ := hQ.2 ⟨p, hp, hpt⟩
    exact ⟨q, Or.inl hq, hqt⟩
  · obtain ⟨q, hq, hqt⟩ := hQ'.2 ⟨p, hp, hpt⟩
    exact ⟨q, Or.inr hq, hqt⟩

end Cslib.PlaceTransitionNet
