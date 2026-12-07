/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Correcting native K-injective homotopy lifts into literal cochain lifts

A quasi-isomorphism becomes invertible in the actual native derived category.
The native K-injective homotopy-class bijection therefore lifts a map into a
K-injective target up to homotopy. When the original quasi-isomorphism is mono
and the target is termwise injective, native injective degree extensions lift
the homotopy components. Subtracting their native null-homotopic cochain map
corrects the chosen lift into a literal factorization.

Quasi-isomorphy of a literal lift is earned from its actual factor equation.
Lifts with homotopic precompositions are homotopic by the same native
K-injective bijection and the actual derived inverse of the original map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.KInjectiveMonoLift

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {A B J : CochainComplex C ℤ} (i : A ⟶ B) [QuasiIso i] [J.IsKInjective]

/-- The native derived inverse and native target bijection earn a homotopy lift. -/
theorem exists_homotopy_lift (g : A ⟶ J) :
    ∃ u : B ⟶ J, Nonempty (Homotopy (i ≫ u) g) := by
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso C
  obtain ⟨uH, hu⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj B) J).surjective
    (e.hom.app B ≫ inv (DerivedCategory.Q.map i) ≫ DerivedCategory.Q.map g ≫ e.inv.app J)
  obtain ⟨u, rfl⟩ := Q.map_surjective uH
  have hQ : Q.map (i ≫ u) = Q.map g := by
    apply (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj A) J).injective
    apply (cancel_mono (e.hom.app J)).1
    calc
      _ = DerivedCategory.Qh.map (Q.map i) ≫ e.hom.app B ≫
          inv (DerivedCategory.Q.map i) ≫ DerivedCategory.Q.map g := by
        simp only [Functor.map_comp, Category.assoc, hu, Iso.inv_hom_id_app_assoc]
      _ = e.hom.app A ≫ DerivedCategory.Q.map g := by
        simpa only [Functor.comp_map, Category.assoc, IsIso.hom_inv_id_assoc] using
          e.hom.naturality_assoc i (inv (DerivedCategory.Q.map i) ≫ DerivedCategory.Q.map g)
      _ = _ := (e.hom.naturality g).symm
  exact ⟨u, ⟨HomotopyCategory.homotopyOfEq _ _ hQ⟩⟩

section Literal

variable [Mono i] [∀ n : ℤ, Injective (J.X n)]

/-- Native injective component extensions correct the actual homotopy lift
to a literal cochain factorization. -/
theorem exists_lift (g : A ⟶ J) : ∃ u : B ⟶ J, i ≫ u = g := by
  obtain ⟨u, ⟨h⟩⟩ := exists_homotopy_lift i g
  let h' : ∀ p q : ℤ, B.X p ⟶ J.X q :=
    fun p q => Injective.factorThru (h.hom p q) (i.f p)
  refine ⟨u - Homotopy.nullHomotopicMap h', ?_⟩
  rw [Preadditive.comp_sub, Homotopy.comp_nullHomotopicMap]
  simp only [h', Injective.comp_factorThru]
  exact h.eq_sub_nullHomotopicMap.symm

end Literal

/-- Actual quasi-isomorphisms in a literal factorization earn quasi-isomorphy
of the resulting lift, without an output comparison-isomorphism input. -/
theorem quasiIso_of_lift (g : A ⟶ J) [QuasiIso g] (u : B ⟶ J) (hu : i ≫ u = g) : QuasiIso u := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have he := congrArg (fun f => homologyMap f q) hu
  simp only [homologyMap_comp] at he
  exact IsIso.of_isIso_fac_left he

/-- Native target faithfulness and the actual derived inverse make lifts with
homotopic precompositions homotopic. -/
def homotopy_of_precomp (u v : B ⟶ J) (h : Homotopy (i ≫ u) (i ≫ v)) : Homotopy u v := by
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso C
  have hD : DerivedCategory.Q.map u = DerivedCategory.Q.map v := by
    apply (cancel_epi (DerivedCategory.Q.map i)).1
    simpa only [Functor.map_comp] using DerivedCategory.Q_map_eq_of_homotopy h
  have hQ : DerivedCategory.Qh.map (Q.map u) = DerivedCategory.Qh.map (Q.map v) := by
    apply (cancel_mono (e.hom.app J)).1
    rw [e.hom.naturality u, e.hom.naturality v, hD]
  exact HomotopyCategory.homotopyOfEq u v
    ((CochainComplex.IsKInjective.Qh_map_bijective (Q.obj B) J).injective hQ)

end CochainComplex.KInjectiveMonoLift
