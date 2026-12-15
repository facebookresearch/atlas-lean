/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Original rank-one coordinates on a native periodic resolution

The inputs are a given native projective resolution, its original free
term charts, and the literal differential equation in those charts. The
scalar's square-zero law, original exact quotient and quotient action are
then derived from that resolution. No resolution or Ext comparison is
supplied as an output hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.ProjectiveResolution.RankOnePeriodic

abbrev regular (R : Type u) [CommRing R] : ModuleCat.{u} R := ModuleCat.of R R

variable {R : Type u} [CommRing R]

/-- The native multiplication map on the original rank-one module. -/
abbrev scalarMap (a : R) : regular R ⟶ regular R :=
  ModuleCat.ofHom (LinearMap.mul R R a)

@[simp] theorem scalarMap_apply (a r : R) : scalarMap a r = a * r := rfl

theorem scalarMap_comp (a b : R) : scalarMap a ≫ scalarMap b = scalarMap (a * b) := by
  ext r
  change b * (a * r) = (a * b) * r
  rw [← mul_assoc, mul_comm b a]

/-- The native free-module map determined by a coefficient value. -/
abbrev freeMap (M : ModuleCat.{u} R) (x : M) : regular R ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)

@[simp] theorem freeMap_apply (M : ModuleCat.{u} R) (x : M) (r : R) :
    freeMap M x r = r • x := rfl

@[simp] theorem freeMap_one (M : ModuleCat.{u} R) (x : M) : freeMap M x (1 : R) = x :=
  one_smul R x

theorem freeMap_eq (M : ModuleCat.{u} R) (f : regular R ⟶ M) :
    f = freeMap M (f (1 : R)) := by
  ext r
  have h := f.hom.map_smul r (1 : R)
  change f (r * 1) = r • f (1 : R) at h
  simpa only [mul_one, freeMap_apply] using h

theorem scalarMap_freeMap (a : R) (M : ModuleCat.{u} R) (x : M) :
    scalarMap a ≫ freeMap M x = freeMap M (a • x) := by
  ext r
  change (a * r) • x = r • (a • x)
  rw [mul_comm a r, mul_smul]

theorem freeMap_postcomp {M N : ModuleCat.{u} R} (f : M ⟶ N) (x : M) :
    freeMap M x ≫ f = freeMap N (f x) := by
  ext r
  exact f.hom.map_smul r x

variable {A : ModuleCat.{u} R} (P : ProjectiveResolution A)
variable (a : R) (e : ∀ n : ℕ, P.complex.X n ≅ regular R)
variable (he : ∀ n : ℕ, P.complex.d (n + 1) n ≫ (e n).hom =
  (e (n + 1)).hom ≫ scalarMap a)

/-- Equality of native term indices transports the given chart without an extra naturality input. -/
theorem chart_cast (i j : ℕ) (h : i = j) :
    (P.complex.XIsoOfEq h).hom ≫ (e j).hom = (e i).hom := by
  cases h
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]

/-- The original differential squares to zero in the actual term charts. -/
theorem scalarMap_squared : scalarMap a ≫ scalarMap a = 0 := by
  apply (cancel_epi (e 2).hom).1
  rw [comp_zero, ← Category.assoc, ← he 1, Category.assoc, ← he 0,
    ← Category.assoc, P.complex.d_comp_d, zero_comp]

/-- The scalar square-zero equation follows from the native complex, before Ext. -/
theorem scalar_squared : a * a = 0 := by
  have h := scalarMap_squared P a e he
  rw [scalarMap_comp] at h
  have h₁ := ConcreteCategory.congr_hom h (1 : R)
  simpa only [scalarMap_apply, mul_one] using h₁

/-- The original rank-one augmentation, obtained from the given native resolution. -/
def quotient : regular R ⟶ A := (e 0).inv ≫ P.π.f 0

theorem quotient_epi : Epi (quotient P e) := by
  dsimp [quotient]
  infer_instance

@[reassoc (attr := simp)]
theorem augmentation_quotient : (e 0).hom ≫ quotient P e = P.π.f 0 := by
  simp only [quotient, Category.assoc, Iso.hom_inv_id_assoc]

@[reassoc (attr := simp)]
theorem scalarMap_quotient : scalarMap a ≫ quotient P e = 0 := by
  apply (cancel_epi (e 1).hom).1
  rw [comp_zero, ← Category.assoc, ← he 0, Category.assoc, augmentation_quotient,
    P.complex_d_comp_π_f_zero]

/-- Exactness of the original quotient is transported from the native degree-zero sequence. -/
theorem quotient_exact :
    (ShortComplex.mk (scalarMap a) (quotient P e) (scalarMap_quotient P a e he)).Exact := by
  let s := ShortComplex.isoMk (e 1) (e 0) (Iso.refl A)
    (he 0).symm (by simpa only [Iso.refl_hom, Category.comp_id] using
      augmentation_quotient P e)
  exact (ShortComplex.exact_iff_of_iso s).1 P.exact₀

/-- Positive-degree exactness retains the original scalar image-kernel equality. -/
theorem scalarMap_exact :
    (ShortComplex.mk (scalarMap a) (scalarMap a) (scalarMap_squared P a e he)).Exact := by
  let s := ShortComplex.isoMk (e 2) (e 1) (e 0) (he 1).symm (he 0).symm
  exact (ShortComplex.exact_iff_of_iso s).1 (P.exact_succ 0)

/-- The native cokernel universal property descends an original free-term map. -/
def quotientDesc {M : ModuleCat.{u} R} (f : regular R ⟶ M)
    (hf : scalarMap a ≫ f = 0) : A ⟶ M := by
  letI := quotient_epi P e
  exact (quotient_exact P a e he).gIsCokernel.desc (CokernelCofork.ofπ f hf)

@[reassoc (attr := simp)]
theorem quotientDesc_fac {M : ModuleCat.{u} R} (f : regular R ⟶ M)
    (hf : scalarMap a ≫ f = 0) : quotient P e ≫ quotientDesc P a e he f hf = f := by
  letI := quotient_epi P e
  exact (quotient_exact P a e he).gIsCokernel.fac
    (CokernelCofork.ofπ f hf) WalkingParallelPair.one

/-- The scalar annihilates the original quotient because its actual augmentation is epi. -/
theorem scalar_quotient_zero (x : A) : a • x = 0 := by
  letI := quotient_epi P e
  obtain ⟨r, rfl⟩ := (ModuleCat.epi_iff_surjective (quotient P e)).1 inferInstance x
  have h := (quotient P e).hom.map_smul a r
  change quotient P e (a * r) = a • quotient P e r at h
  have h₀ := ConcreteCategory.congr_hom (scalarMap_quotient P a e he) r
  change quotient P e (a * r) = 0 at h₀
  exact h.symm.trans h₀

/-- The quotient is generated by the original image of one. -/
theorem quotient_apply (r : R) : quotient P e r = r • quotient P e (1 : R) := by
  have h := (quotient P e).hom.map_smul r (1 : R)
  simpa only [smul_eq_mul, mul_one] using h

/-- A nontrivial original quotient has a nonzero original unit image. -/
theorem quotient_one_ne_zero [Nontrivial A] : quotient P e (1 : R) ≠ 0 := by
  intro h
  letI := quotient_epi P e
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  obtain ⟨r, hr⟩ := (ModuleCat.epi_iff_surjective (quotient P e)).1 inferInstance x
  have h₀ : quotient P e r = 0 := by rw [quotient_apply, h, smul_zero]
  exact hx (hr.symm.trans h₀)

end CategoryTheory.ProjectiveResolution.RankOnePeriodic
