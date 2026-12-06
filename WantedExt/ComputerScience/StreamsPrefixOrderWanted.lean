/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.Kahn.Stream
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Hom.Basic

/-!
# Streams and the prefix order

For a set `D`, `D^ω` is the set of finite or countably infinite sequences of elements of `D`,
including the empty sequence `Λ`. For `X, Y ∈ D^ω`, `X ⊑ Y` when `X` is an initial segment of
`Y`; this is a partial order with least element `Λ`. For partial orders `A` and `B` in which
every increasing chain has a least upper bound, a map `f : A → B` is _continuous_ when
`f (lim a) = lim (f a)` for every increasing chain `a` of `A`; a continuous map is monotone.

Streams, the prefix order, and its partial order with least element are the proved
`Cslib.Foundations.Semantics.Kahn.Stream` model: `Stream D` with `Stream.IsPrefix` as `≤`
and the empty stream `⊥`. An increasing chain is an increasing ω-sequence `c : ℕ →o A`
(Kahn's `X₁ ⊆ X₂ ⊆ ⋯`), never the empty chain: chain-completeness asks for no least element
and continuity preserves only nonempty chain suprema, so continuous maps need not be strict.
Continuity is stated below as preservation of least upper bounds of ω-chains, the content of
`f (lim a) = lim (f a)` without choosing representatives of the bounds; cf. Mathlib's
`OmegaCompletePartialOrder.ωScottContinuous`.

Source: G. Kahn, _The semantics of a simple language for parallel programming_, IFIP Congress
74, 1974, Sections 2.2.2 ("Sequence domains") and 2.2.4 ("Continuous mappings"),
https://perso.ensta.fr/~chapoutot/various/kahn_networks.pdf
-/

namespace Cslib.Foundations.Semantics.Kahn

/-- **Chain-complete partial orders.** Every increasing ω-chain `c : ℕ →o A` (Kahn's
`X₁ ⊆ X₂ ⊆ ⋯`) has a least upper bound; the setting of Kahn's continuous maps. Only
nonempty ω-sequences are quantified over, so this asks for no least element. -/
public def IsChainComplete (A : Type*) [PartialOrder A] : Prop :=
  ∀ c : ℕ →o A, ∃ a, IsLUB (Set.range c) a

/-- **Kahn continuity.** A map `f : A → B` between partial orders is continuous when it sends
the least upper bound of every increasing ω-chain to a least upper bound of the pointwise
image: `f (lim a) = lim (f a)` for every increasing chain `a` of `A`. Since chains are
nonempty ω-sequences, this does not force `f ⊥ = ⊥`: continuous maps need not be strict. -/
public def IsChainContinuous {A B : Type*} [PartialOrder A] [PartialOrder B]
    (f : A → B) : Prop :=
  ∀ (c : ℕ →o A) (a : A), IsLUB (Set.range c) a → IsLUB (Set.range (f ∘ c)) (f a)

/-- **Streams form a prefix order with least element, and continuous maps are monotone.**
For every `D`, the prefix order on `Cslib.Foundations.Semantics.Kahn.Stream D` is reflexive,
transitive and antisymmetric, with the empty stream `⊥` least. For partial orders `A` and `B`
in which every increasing ω-chain has a least upper bound, every continuous `f : A → B` is
monotone.

Source: G. Kahn, _The semantics of a simple language for parallel programming_, IFIP Congress
74, 1974, Sections 2.2.2 ("Sequence domains") and 2.2.4 ("Continuous mappings"). -/
public theorem_wanted streams_prefixOrder_chainContinuous_monotone (D : Type*)
    {A B : Type*} [PartialOrder A] [PartialOrder B]
    (hA : IsChainComplete A) (hB : IsChainComplete B) (f : A → B)
    (hf : IsChainContinuous f) :
    (∀ s : Stream D, s ≤ s) ∧
    (∀ s t u : Stream D, s ≤ t → t ≤ u → s ≤ u) ∧
    (∀ s t : Stream D, s ≤ t → t ≤ s → s = t) ∧
    (∀ s : Stream D, (⊥ : Stream D) ≤ s) ∧
    Monotone f

end Cslib.Foundations.Semantics.Kahn
