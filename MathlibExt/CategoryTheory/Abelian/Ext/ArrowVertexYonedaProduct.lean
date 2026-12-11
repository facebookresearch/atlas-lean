/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ArrowTargetInflation
public import MathlibExt.CategoryTheory.Abelian.Ext.ArrowDegreeShift
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# Yoneda composition with the vertex extension

Target-vertex inflation sends a base Ext class to an actual diagram Ext
class. Precomposition with the native vertex extension is an actual
Yoneda product. Both adjacent identity-diagram Ext terms vanish, so the
contravariant native Ext sequence makes this product map bijective.
There is no projectivity or preservation-of-injectives premise.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups and their computation by resolutions
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open scoped ZeroObject

universe u v e e'

namespace CategoryTheory.ArrowVertex

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{e} C] [HasExt.{e'} (Diagrams C)]

/-- The identity-arrow diagram has no Ext to a target-supported diagram. -/
theorem diagonalToTargetExt_eq_zero (A B : C) (n : ℕ)
    (z : Ext.{e'} ((diagonal C).obj A) ((target C).obj B) n) : z = 0 := by
  let E : Ext.{e'} ((diagonal C).obj A) ((target C).obj B) n ≃+
      Ext.{e} A (0 : C) n := (diagonalSourceAdjunction C).extEquiv
  have hz : E z = 0 := by
    cases n with
    | zero =>
        apply Ext.addEquiv₀.injective
        exact (isZero_zero C).eq_of_tgt _ _
    | succ n => exact Ext.eq_zero_of_injective (E z)
  exact E.injective (hz.trans (map_zero E).symm)

/-- Compose the native vertex extension at `A` with the actual target-vertex
inflation of the base class. The degree is `1+n=n+1`. -/
def vertexYonedaProduct (A B : C) (n : ℕ) :
    Ext.{e} A B n →+ Ext.{e'} ((source C).obj A) ((target C).obj B) (n + 1) :=
  ((sequence_shortExact C A).extClass.precomp ((target C).obj B) (Nat.add_comm 1 n)).comp
    ((target C).mapExtAddHom A B n)

private theorem vertexYonedaProduct_kernel (A B : C) (n : ℕ)
    (β : Ext.{e} A B n) (hβ : vertexYonedaProduct A B n β = 0) : β = 0 := by
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ (sequence_shortExact C A)
    ((target C).obj B) (β.mapExactFunctor (target C)) (Nat.add_comm 1 n) hβ
  rw [diagonalToTargetExt_eq_zero A B n z, Ext.comp_zero] at hz
  apply (target_mapExtAddHom_bijective A B n).injective
  exact hz.symm.trans (map_zero ((target C).mapExtAddHom A B n)).symm

/-- The actual vertex Yoneda map is injective, by native Ext exactness and
the exact evaluation adjunction. -/
theorem vertexYonedaProduct_injective (A B : C) (n : ℕ) :
    Function.Injective (vertexYonedaProduct A B n) := by
  intro β γ h
  apply sub_eq_zero.mp
  apply vertexYonedaProduct_kernel A B n
  rw [map_sub, h, sub_self]

/-- Every positive-degree vertex class is represented by the actual Yoneda
product with a target-inflated base class. -/
theorem vertexYonedaProduct_surjective (A B : C) (n : ℕ) :
    Function.Surjective (vertexYonedaProduct A B n) := by
  intro z
  obtain ⟨γ, hγ⟩ := Ext.contravariant_sequence_exact₃ (sequence_shortExact C A)
    ((target C).obj B) z
    (diagonalToTargetExt_eq_zero A B (n + 1)
      ((Ext.mk₀ ((projection C).app A)).comp z (zero_add (n + 1))))
    (Nat.add_comm 1 n)
  obtain ⟨β, hβ⟩ := (target_mapExtAddHom_bijective A B n).surjective γ
  refine ⟨β, ?_⟩
  change (sequence_shortExact C A).extClass.comp
    (β.mapExactFunctor (target C)) (Nat.add_comm 1 n) = z
  rw [show β.mapExactFunctor (target C) = γ from hβ]
  exact hγ

/-- The actual Yoneda product is a bijection. This states a property of
the native product map, rather than defining a transported multiplication. -/
theorem vertexYonedaProduct_bijective (A B : C) (n : ℕ) :
    Function.Bijective (vertexYonedaProduct A B n) :=
  ⟨vertexYonedaProduct_injective A B n, vertexYonedaProduct_surjective A B n⟩

/-- For ordinary maps, the vertex product is exactly the original native
connecting coordinate. This fixes the degree-zero normalization. -/
theorem vertexYonedaProduct_mk₀ (A B : C) (f : A ⟶ B) :
    vertexYonedaProduct A B 0 (Ext.mk₀ f) =
      (degreeShiftEquiv A B 0).symm (Ext.mk₀ f) := by
  change (sequence_shortExact C A).extClass.comp
      ((Ext.mk₀ f).mapExactFunctor (target C)) (zero_add 1) = _
  rw [Ext.mapExactFunctor_mk₀]
  have h := ShortComplex.ShortExact.extClass_naturality
    (sequence_shortExact C A) (sequence_shortExact C B) (sequenceMap C f)
  change (sequence_shortExact C A).extClass.comp (Ext.mk₀ ((target C).map f))
      (add_zero 1) =
    (Ext.mk₀ ((source C).map f)).comp (sequence_shortExact C B).extClass
      (zero_add 1) at h
  rw [h]
  have hsource : baseSourceExtEquiv A B 0 (Ext.mk₀ f) =
      Ext.mk₀ ((source C).map f) := by
    change (evalSourceAdjunction C).extEquiv (Ext.mk₀ f) = _
    rw [Adjunction.extEquiv_mk₀]
    simp only [evalSourceAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rw [degreeShiftEquiv_symm_apply, hsource]

end CategoryTheory.ArrowVertex
