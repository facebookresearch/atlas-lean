/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Pairwise
public import Mathlib.Order.Disjoint

@[expose] public section

set_option autoImplicit false

namespace WantedExt.GameTheory.KidneyExchangeWanted

def IsExchange {V : Type*} (G : Digraph V) (e : List V) : Prop :=
  e.Nodup ∧ 2 ≤ e.length ∧
  (∀ (i : ℕ) (h1 : i < e.length) (h2 : i + 1 < e.length),
    G.Adj (e[i]'h1) (e[i + 1]'h2)) ∧
  (∀ (h0 : 0 < e.length) (hl : e.length - 1 < e.length),
    G.Adj (e[e.length - 1]'hl) (e[0]'h0))

def IsAllocation {V : Type*} [DecidableEq V] (G : Digraph V)
    (M : Finset (List V)) : Prop :=
  (∀ e ∈ M, IsExchange G e) ∧
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset

def matched {V : Type*} [DecidableEq V] (M : Finset (List V))
    (S : Finset V) : Finset V :=
  S ∩ M.biUnion (fun e => e.toFinset)

structure Predicates (V : Type*) [Fintype V] [DecidableEq V]
    (G : Digraph V) (k : ℕ) (H : Type*) (pool : H → Finset V) where
  IsKEfficient : Finset (List V) → Prop
  IsKMaximal : Finset (List V) → Prop
  IsIndividuallyRational : Finset (List V) → Prop
  efficient_iff : ∀ M, IsKEfficient M ↔
    (IsAllocation G M ∧ (∀ e ∈ M, e.length ≤ k) ∧
    ∀ M' : Finset (List V), IsAllocation G M' → (∀ e ∈ M', e.length ≤ k) →
      (matched M' Finset.univ).card ≤ (matched M Finset.univ).card)
  maximal_iff : ∀ M, IsKMaximal M ↔
    (IsAllocation G M ∧ (∀ e ∈ M, e.length ≤ k) ∧
    ∀ M' : Finset (List V), IsAllocation G M' → (∀ e ∈ M', e.length ≤ k) →
      ¬ (matched M Finset.univ ⊂ matched M' Finset.univ))
  rational_iff : ∀ M, IsIndividuallyRational M ↔
    (IsAllocation G M ∧
    ∀ h : H, ∀ M_h : Finset (List V), IsAllocation G M_h →
      (∀ e ∈ M_h, e.length ≤ k) → (∀ e ∈ M_h, ∀ v ∈ e, v ∈ pool h) →
      (matched M_h (pool h)).card ≤ (matched M (pool h)).card)

/-- **Kidney exchange pools, allocations and individual rationality.** `V` is a finite type of
incompatible patient–donor pairs and `G : Digraph V` is the compatibility graph (an edge
`u → v` means the donor of `u` is compatible with the patient of `v`; exchanges use distinct
vertices, so self-pairs are never used). An exchange is a list of at least two distinct pairs
with consecutive edges plus a closing edge; its size is its length (`IsExchange`). An allocation
is a finite set of pairwise vertex-disjoint exchanges (`IsAllocation`), and `matched M S` is the
`M(V')` notation: the pairs of `S` belonging to an exchange of `M`. For a fixed size limit `k ≥ 2`
(`hk`), `IsKEfficient` and `IsKMaximal` are allocations with all exchange sizes at most `k` that
maximize the number of matched pairs and are maximal under inclusion of matched pairs,
respectively. A program has finitely many hospitals `H` with pairwise disjoint pools (`hdisj`)
covering all pairs (`hcover`), with underlying graph `G`. `IsIndividuallyRational` holds of an
allocation `M` when no hospital can match strictly more of its own pool with a bounded allocation
using only its own pairs; following the page, the size limit applies to the deviating allocations.

Sources: Itai Ashlagi and Alvin E. Roth, "Free riding and participation in large scale,
multi-hospital kidney exchange", Theoretical Economics 9 (2014), 817–863, Sections 2.1–2.2,
https://doi.org/10.3982/TE1357. -/
def_wanted kidneyExchangePredicates {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (k : ℕ) (hk : 2 ≤ k)
    {H : Type*} [Fintype H] (pool : H → Finset V)
    (hdisj : Pairwise fun h₁ h₂ => Disjoint (pool h₁) (pool h₂))
    (hcover : Finset.univ.biUnion pool = Finset.univ) :
    Predicates V G k H pool

end WantedExt.GameTheory.KidneyExchangeWanted
