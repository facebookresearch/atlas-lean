/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Nowhere dense graph classes

A class of simple undirected graphs is nowhere dense when, for each depth `d`,
some complete graph is too large to occur as a depth-`d` minor of any member.
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.GraphTheory.NowhereDenseWanted

def IsDepthMinorModelAtMost {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V)
    (d : ℕ) (branch : W → Set V) : Prop :=
  Set.univ.PairwiseDisjoint branch ∧
  (∀ i, ∃ c ∈ branch i, ∀ v ∈ branch i,
    ∃ p : G.Walk c v, p.length ≤ d ∧ ∀ w ∈ p.support, w ∈ branch i) ∧
  (∀ i j, H.Adj i j → ∃ u ∈ branch i, ∃ w ∈ branch j, G.Adj u w)

def IsDepthMinorAtMost {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V)
    (d : ℕ) : Prop :=
  ∃ branch : W → Set V, IsDepthMinorModelAtMost H G d branch

/-- **Nowhere dense graph classes.** A class `C` of simple undirected graphs, whose
members need not be finite, is nowhere dense when for every depth `d` there is a
clique size `m ≥ 1` such that the complete graph `K_m` is not a depth-`d` minor of
any member of `C`: `P C ↔ ∀ d, ∃ m ≥ 1, ∀ G ∈ C, ¬ IsDepthMinorAtMost K_m G d`.
A depth-`d` minor model of `H` in `G` is a family of pairwise-disjoint branch sets
indexed by the vertices of `H`, each with a center reaching every vertex of the set
by a walk of length at most `d` staying inside the set, such that every edge of `H`
is witnessed by a `G`-edge joining the corresponding branch sets
(`IsDepthMinorModelAtMost`, `IsDepthMinorAtMost`); extra edges may be deleted, so
only the forward edge implication is required.

Source: H. Adler and I. Adler, "Interpreting nowhere dense graph classes as a
classical notion of model theory", _European Journal of Combinatorics_ 36 (2014),
322–330, §2, definitions of an `r`-minor and of nowhere density around Fact 1,
<https://doi.org/10.1016/j.ejc.2013.06.048>. -/
public def_wanted nowhereDense :
    { P : (∀ {V : Type}, SimpleGraph V → Prop) → Prop //
      ∀ C, P C ↔ ∀ d : ℕ, ∃ m : ℕ, 1 ≤ m ∧
        ∀ (V : Type) (G : SimpleGraph V), C G →
          ¬ IsDepthMinorAtMost (SimpleGraph.completeGraph (Fin m)) G d }

end WantedExt.GraphTheory.NowhereDenseWanted
