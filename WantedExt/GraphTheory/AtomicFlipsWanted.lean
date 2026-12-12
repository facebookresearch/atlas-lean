/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

namespace WantedExt.GraphTheory.AtomicFlips

abbrev AtomicFlip (V : Type*) := Set V × Set V

def AtomicFlipOperation (V : Type*) :=
  { flip : SimpleGraph V → AtomicFlip V → SimpleGraph V //
    ∀ (G : SimpleGraph V) (F : AtomicFlip V) (u v : V),
      (flip G F).Adj u v ↔ u ≠ v ∧
        Xor (G.Adj u v) ((u ∈ F.1 ∧ v ∈ F.2) ∨ (u ∈ F.2 ∧ v ∈ F.1)) }

def applyAtomicFlips {V : Type*} (flip : AtomicFlipOperation V) (G : SimpleGraph V)
    (flips : Finset (AtomicFlip V)) (order : List (AtomicFlip V))
    (_horder : (order : Multiset (AtomicFlip V)) = flips.val) : SimpleGraph V :=
  order.foldl flip.val G

/-- **Atomic flips.** An atomic flip is a pair `F = (A, B)` of arbitrary, possibly
 overlapping vertex subsets. The operation sends `G` to the simple graph on the same
 vertex type with adjacency
 `u ≠ v ∧ Xor (G.Adj u v) ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))`.
 Thus either membership test triggers one toggle, including when both tests hold;
 taking `A = B` complements precisely the pairs of distinct vertices in `A`.
 For a finite set of flips, `applyAtomicFlips` applies the operation successively
 in a supplied ordering containing each flip exactly once.

 Source: Gajarský et al., *Flipper Games for Monadically Stable Graph Classes*,
 ICALP 2023, §2, “Flips”, p. 128:8,
 https://doi.org/10.4230/LIPIcs.ICALP.2023.128. -/
public def_wanted atomicFlip (V : Type*) : AtomicFlipOperation V

end WantedExt.GraphTheory.AtomicFlips
