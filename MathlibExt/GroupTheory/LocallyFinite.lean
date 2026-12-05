/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import MathlibExt.GroupTheory.GroupClassesShared

@[expose] public section

/-!
# Locally finite groups, involutions, and elements of even order

A group is *locally finite* when each of its finitely generated subgroups is finite. An
*involution* is an element of order exactly two, and an element has *even order* when its order
is finite and even. Periodic (torsion) groups are Mathlib's `IsMulTorsion`.

The predicates here are shared with the Kourovka Notebook statements that use them, so that
they share one definition.
-/

namespace Group

universe u v

/-- An involution is an element of order exactly two. -/
def IsInvolution {G : Type u} [Group G] (g : G) : Prop :=
  orderOf g = 2

/-- An element has even order when its order is finite and even. -/
def HasEvenOrder {G : Type u} [Group G] (g : G) : Prop :=
  IsOfFinOrder g ∧ Even (orderOf g)

/-- A group is locally finite when the closure of every finite subset is finite. -/
def IsLocallyFinite (G : Type u) [Group G] : Prop :=
  MathlibExt.GroupTheory.GroupClassesShared.IsLocallyFinite G

/-- Local finiteness pulls back along an injective group homomorphism. -/
theorem IsLocallyFinite.of_injective
    {G : Type u} {K : Type v} [Group G] [Group K]
    (hG : IsLocallyFinite G) (f : K →* G) (hf : Function.Injective f) :
    IsLocallyFinite K := by
  classical
  show ∀ s : Finset K, Finite (Subgroup.closure (s : Set K))
  intro s
  let : Finite (Subgroup.map f (Subgroup.closure (s : Set K))) := by
    have h := hG (s.image f)
    rwa [Finset.coe_image, ← MonoidHom.map_closure] at h
  exact Finite.of_equiv (Subgroup.map f (Subgroup.closure (s : Set K)))
    ((Subgroup.closure (s : Set K)).equivMapOfInjective f hf).symm

/-- Every involution has finite even order. -/
theorem IsInvolution.hasEvenOrder
    {G : Type u} [Group G] {g : G} (hg : IsInvolution g) : HasEvenOrder g := by
  constructor
  · rw [← orderOf_ne_zero_iff, hg]
    decide
  · rw [hg]
    exact even_two

/-- Having locally finite centralizers for all even-order elements is equivalent to
having locally finite centralizers for all involutions. -/
theorem locallyFinite_evenOrderCentralizers_iff_involutionCentralizers
    (G : Type u) [Group G] :
    (∀ g : G, HasEvenOrder g →
      IsLocallyFinite (Subgroup.centralizer ({g} : Set G))) ↔
    (∀ t : G, IsInvolution t →
      IsLocallyFinite (Subgroup.centralizer ({t} : Set G))) := by
  constructor
  · intro h t ht
    exact h t ht.hasEvenOrder
  · intro h g hg
    let t : G := g ^ (orderOf g / 2)
    have ht : IsInvolution t := by
      exact orderOf_pow_orderOf_div (orderOf_ne_zero_iff.mpr hg.1) hg.2.two_dvd
    have hcentralizer :
        Subgroup.centralizer ({g} : Set G) ≤ Subgroup.centralizer ({t} : Set G) := by
      intro x hx
      rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
      exact (show Commute x g from hx).pow_right (orderOf g / 2)
    exact (h t ht).of_injective
      (Subgroup.inclusion hcentralizer) (Subgroup.inclusion_injective hcentralizer)

end Group
