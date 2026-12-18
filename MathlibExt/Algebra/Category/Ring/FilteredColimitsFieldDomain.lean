/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Filtered colimits of fields and of integral domains

A colimit, in commutative rings with identity, of a nonempty filtered diagram of fields is a
field, and a colimit of a filtered diagram of integral domains is an integral domain. The
transition homomorphisms need not be injective.

## Main results

* `CommRingCat.FilteredColimit.isField_of_isColimit`: a colimit of a nonempty filtered diagram of
  fields is a field.
* `CommRingCat.FilteredColimit.isDomain_of_isColimit`: a colimit of a filtered diagram of integral
  domains is an integral domain.

## Implementation notes

As in Mathlib's `CommRingCat.FilteredColimit.isLocalRing_of_isColimit`, a diagram is a functor
`F : J ⥤ CommRingCat` from a small category and the colimit is the vertex of any colimit cocone.
That each stage is a field is the property `IsField` of its commutative ring. The domain result
also allows the empty category, whose colimit is an initial commutative ring.

## References

* [A. Altman and S. Kleiman, *A Term of Commutative Algebra* (Exercise (7.9)(2) and (3), p. 44,
  and solution, p. 183; (2.3), p. 7)][altman2013term]
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace CommRingCat.FilteredColimit

variable {J : Type u} [SmallCategory J] (F : J ⥤ CommRingCat.{u}) {c : Cocone F}

/-- **A filtered colimit of fields is a field.** Let $J$ be a nonempty small filtered category and
$F$ a diagram on $J$ of commutative rings with identity and unital homomorphisms, in which every
stage $F(j)$ is a field. Then the vertex of every colimit cocone of $F$ in commutative rings with
identity is a field.

Source: [A. Altman and S. Kleiman, *A Term of Commutative Algebra* (Exercise (7.9)(3), p. 44, and
solution, p. 183)][altman2013term]. -/
theorem isField_of_isColimit [IsFiltered J] (hF : ∀ j, IsField (F.obj j)) (hc : IsColimit c) :
    IsField c.pt := by
  have : ∀ j, Nontrivial (F.obj j) := fun j => (hF j).nontrivial
  have : Nontrivial c.pt := FilteredColimits.nontrivial hc
  refine ⟨exists_pair_ne _, mul_comm, fun {x} hx => ?_⟩
  obtain ⟨j, y, rfl⟩ := Concrete.isColimit_exists_rep F hc x
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (map_zero _)
  obtain ⟨z, hz⟩ := (hF j).mul_inv_cancel hy
  exact ⟨c.ι.app j z, by rw [← map_mul, hz, map_one]⟩

/-- **A filtered colimit of integral domains is an integral domain.** Let $J$ be a small filtered
category, possibly empty, and $F$ a diagram on $J$ of commutative rings with identity and unital
homomorphisms, which need not be injective, in which every stage $F(j)$ is an integral domain.
Then the vertex of every colimit cocone of $F$ in commutative rings with identity is an integral
domain.

Source: [A. Altman and S. Kleiman, *A Term of Commutative Algebra* (Exercise (7.9)(2), p. 44, and
solution, p. 183; (2.3), p. 7, for integral domains)][altman2013term]. -/
theorem isDomain_of_isColimit [IsFilteredOrEmpty J] [∀ j, IsDomain (F.obj j)]
    (hc : IsColimit c) : IsDomain c.pt := by
  have : Nontrivial c.pt := FilteredColimits.nontrivial hc
  cases isEmpty_or_nonempty J
  · let hi := isColimitEquivIsInitialOfIsEmpty _ _ hc
    let φ : c.pt ⟶ CommRingCat.of (ULift.{u} ℤ) := hi.to _
    let ψ : CommRingCat.of (ULift.{u} ℤ) ⟶ c.pt :=
      ofHom ((Int.castRingHom c.pt).comp ULift.ringEquiv.toRingHom)
    have hψφ : φ ≫ ψ = 𝟙 _ := hi.hom_ext _ _
    refine Function.Injective.isDomain (ULift.ringEquiv.toRingHom.comp φ.hom) fun a b hab => ?_
    have hφ : φ.hom a = φ.hom b := ULift.ringEquiv.injective hab
    have h := congr($(hψφ).hom a)
    have h' := congr($(hψφ).hom b)
    simp only [comp_apply, hom_id, RingHom.id_apply] at h h'
    rw [← h, ← h']
    exact congrArg _ hφ
  · have : IsFiltered J := ⟨⟩
    have : NoZeroDivisors c.pt := ⟨fun {x y} hxy => ?_⟩
    · exact NoZeroDivisors.to_isDomain _
    obtain ⟨i, a, rfl⟩ := Concrete.isColimit_exists_rep F hc x
    obtain ⟨k, b, rfl⟩ := Concrete.isColimit_exists_rep F hc y
    obtain ⟨l, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs i k
    have ha : c.ι.app i a = c.ι.app l (F.map f a) := by rw [← c.w f, comp_apply]
    have hb : c.ι.app k b = c.ι.app l (F.map g b) := by rw [← c.w g, comp_apply]
    rw [ha, hb] at hxy ⊢
    have h0 : c.ι.app l (F.map f a * F.map g b) = c.ι.app l 0 := by
      rw [map_mul, map_zero]
      exact hxy
    obtain ⟨m, f', g', h⟩ := Concrete.isColimit_exists_of_rep_eq F hc _ _ h0
    rw [map_mul, map_zero, mul_eq_zero] at h
    rcases h with h | h
    · left
      rw [← c.w f', comp_apply, h, map_zero]
    · right
      rw [← c.w f', comp_apply, h, map_zero]

end CommRingCat.FilteredColimit
