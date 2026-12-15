/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicExt

/-!
# Degree-zero coefficient cycles of the original periodic quotient

The native cokernel universal property identifies coefficient cycles with
maps from the original quotient. Native Ext in degree zero then gives
the degree-zero reader, retaining those original descended maps and their
coefficient naturality.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u

namespace CategoryTheory.ProjectiveResolution.RankOnePeriodic

variable {R : Type u} [CommRing R]
variable [HasExt.{w} (ModuleCat.{u} R)]
variable {A : ModuleCat.{u} R} (P : ProjectiveResolution A)
variable (a : R) (e : ∀ n : ℕ, P.complex.X n ≅ regular R)
variable (he : ∀ n : ℕ, P.complex.d (n + 1) n ≫ (e n).hom =
  (e (n + 1)).hom ≫ scalarMap a)

/-- Descend the original free-term map of a coefficient cycle through the actual quotient. -/
def coefficientHom (M : ModuleCat.{u} R) (x : cycles a M) : A ⟶ M :=
  quotientDesc P a e he (freeMap M x.val) (by
    rw [scalarMap_freeMap, show a • x.val = 0 from x.property, freeMap_zero])

@[reassoc (attr := simp)]
theorem coefficientHom_fac (M : ModuleCat.{u} R) (x : cycles a M) :
    quotient P e ≫ coefficientHom P a e he M x = freeMap M x.val :=
  quotientDesc_fac P a e he _ _

def coefficientHomMap (M : ModuleCat.{u} R) : cycles a M →+ (A ⟶ M) where
  toFun := coefficientHom P a e he M
  map_zero' := by
    letI := quotient_epi P e
    apply (cancel_epi (quotient P e)).1
    simp only [coefficientHom_fac, AddSubgroup.coe_zero, freeMap_zero, comp_zero]
  map_add' x y := by
    letI := quotient_epi P e
    apply (cancel_epi (quotient P e)).1
    simp only [coefficientHom_fac, Preadditive.comp_add, AddSubgroup.coe_add, freeMap_add]

theorem coefficientHom_injective (M : ModuleCat.{u} R) :
    Function.Injective (coefficientHom P a e he M) := by
  intro x y h
  have h' := congrArg (fun f => quotient P e ≫ f) h
  rw [coefficientHom_fac, coefficientHom_fac] at h'
  apply Subtype.ext
  simpa only [freeMap_one] using ConcreteCategory.congr_hom h' (1 : R)

theorem coefficientHom_surjective (M : ModuleCat.{u} R) :
    Function.Surjective (coefficientHom P a e he M) := by
  intro f
  let g := quotient P e ≫ f
  let x := g (1 : R)
  have hfree : g = freeMap M x := freeMap_eq M g
  have h₀ : scalarMap a ≫ g = 0 := by
    rw [g, ← Category.assoc, scalarMap_quotient, zero_comp]
  rw [hfree, scalarMap_freeMap] at h₀
  have hx : a • x = 0 := by
    simpa only [freeMap_one] using ConcreteCategory.congr_hom h₀ (1 : R)
  refine ⟨⟨x, hx⟩, ?_⟩
  letI := quotient_epi P e
  apply (cancel_epi (quotient P e)).1
  rw [coefficientHom_fac]
  exact hfree.symm

/-- The computed coefficient-cycle map is the native original-quotient Hom equivalence. -/
def homCyclesEquiv (M : ModuleCat.{u} R) : cycles a M ≃+ (A ⟶ M) :=
  AddEquiv.ofBijective (coefficientHomMap P a e he M)
    ⟨coefficientHom_injective P a e he M, coefficientHom_surjective P a e he M⟩

/-- Native degree-zero Ext uses the same original descended coefficient maps. -/
def zeroExtEquiv (M : ModuleCat.{u} R) : cycles a M ≃+ Ext.{w} A M 0 :=
  (homCyclesEquiv P a e he M).trans Ext.addEquiv₀.symm

theorem zeroExtEquiv_coefficient (M : ModuleCat.{u} R) (x : cycles a M) :
    Ext.addEquiv₀ (zeroExtEquiv P a e he M x) = coefficientHom P a e he M x := by
  change Ext.addEquiv₀ (Ext.addEquiv₀.symm (coefficientHom P a e he M x)) = _
  exact Ext.addEquiv₀.apply_symm_apply _

/-- The original descended maps are natural for actual coefficient morphisms. -/
theorem coefficientHom_naturality {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (x : cycles a M) : coefficientHom P a e he M x ≫ f =
      coefficientHom P a e he N ⟨f x.val, by
        change a • f x.val = 0
        rw [← f.hom.map_smul, show a • x.val = 0 from x.property]
        exact f.hom.map_zero⟩ := by
  letI := quotient_epi P e
  apply (cancel_epi (quotient P e)).1
  rw [← Category.assoc, coefficientHom_fac, coefficientHom_fac, freeMap_postcomp]

end CategoryTheory.ProjectiveResolution.RankOnePeriodic
