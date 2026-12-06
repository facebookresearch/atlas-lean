/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.PFilter
public import Mathlib.Order.Bounds.Defs
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Generic filters on set-sized forcing notions

The order of the forcing is a chosen preorder, not the inclusion order on sets. Its conditions
are represented by the members of a ZFC set, so both the forcing and its dense subsets have
literal codes in the same set-theoretic universe.

## References

* A. Miquel, *An Introduction to Forcing*, Chapter 3, Definitions 3.12–3.18.
* P. Koepke, *Models of Set Theory I*, §§8–9.
-/

@[expose] public section

namespace ZFSet

universe u v

/-- The forcing triple is `(P, (R, e(⊤)))`, with both ordered pairs encoded as Kuratowski
pairs. Here `e` identifies the conditions with the elements of `P`, `e(⊤)` codes the greatest
condition, and `R` consists exactly of the pairs `(x, y) ∈ P × P` satisfying `e⁻¹(x) ≤ e⁻¹(y)`
in the forcing preorder. -/
noncomputable def forcingTriple {α : Type v} [Preorder α] [OrderTop α] (P : ZFSet.{u})
    (e : α ≃ P) : ZFSet.{u} :=
  pair P (pair (pairSep (fun x y => ∃ (hx : x ∈ P) (hy : y ∈ P),
    e.symm ⟨x, hx⟩ ≤ e.symm ⟨y, hy⟩) P P) (e ⊤).val)

/-- A filter `G` is generic over `M` for the forcing notion presented by `e` if and only if
`M` is transitive, `M` contains the coded forcing triple, and `G` meets every dense `D ⊆ P`
that belongs to `M`. Explicitly, for every such `D` for which each condition `q` has a stronger
condition `p ≤ q` with `e(p) ∈ D`, some condition `p ∈ G` satisfies `e(p) ∈ D`. -/
def IsGenericForcingFilter {α : Type v} [Preorder α] [OrderTop α] (P M : ZFSet.{u})
    (e : α ≃ P) (G : Order.PFilter α) : Prop :=
  M.IsTransitive ∧ P.forcingTriple e ∈ M ∧
    ∀ D ∈ M, D ⊆ P → IsCoinitial {p : α | (e p).val ∈ D} → ∃ p ∈ G, (e p).val ∈ D

/-- A filter generic over `M` is generic over any smaller transitive ground set containing the
same forcing notion: it already meets the required dense sets. -/
theorem IsGenericForcingFilter.of_subset {α : Type v} [Preorder α] [OrderTop α]
    {P M N : ZFSet.{u}} {e : α ≃ P} {G : Order.PFilter α} (hG : IsGenericForcingFilter P M e G)
    (hN : N.IsTransitive) (hP : P.forcingTriple e ∈ N) (hNM : N ⊆ M) :
    IsGenericForcingFilter P N e G := ⟨hN, hP, fun D hD => hG.2.2 D (hNM hD)⟩

end ZFSet
