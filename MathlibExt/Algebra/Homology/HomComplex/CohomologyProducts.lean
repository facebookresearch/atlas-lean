/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Homology.DerivedCategory.SmallShiftedHom

/-!
# Products of Hom-complex cohomology classes

Composition of homogeneous cocycles descends to their cohomology classes.
For composable cochains x and y of degrees p and q, the differential obeys
d(xy)=x d(y)+(-1)^q d(x)y. Thus a boundary in either factor gives a boundary
of the product; the left-boundary formula retains the degree-q sign.

The product is additive in both variables, associative, and agrees with
shifted composition in the derived category. Degree-zero classes of complex
maps act by their original precomposition and postcomposition.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CochainComplex.HomComplex

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L M N : CochainComplex C ℤ} {p q r : ℤ}

namespace CohomologyClass

private def cocycleRightProduct (x : Cocycle K L p) (h : p + q = r) :
    Cocycle L M q →+ CohomologyClass K M r where
  toFun y := mk (x.comp y h)
  map_zero' := by
    rw [← mk_zero K M r]
    apply congrArg mk
    apply Subtype.ext
    exact Cochain.comp_zero x.1 h
  map_add' y y' := by
    rw [← mk_add]
    apply congrArg mk
    apply Subtype.ext
    exact Cochain.comp_add x.1 y.1 y'.1 h

private theorem rightBoundary_product_zero (x : Cocycle K L p) (h : p + q = r) :
    coboundaries L M q ≤ (cocycleRightProduct x h).ker := by
  rintro ⟨y, hy⟩ ⟨m, hm, z, rfl⟩
  change mk (x.comp ⟨δ m q z, hy⟩ h) = 0
  rw [mk_eq_zero_iff]
  refine ⟨p + m, by omega, x.1.comp z rfl, ?_⟩
  simpa only [Cocycle.δ_eq_zero, Cochain.zero_comp, smul_zero, add_zero] using
    δ_comp x.1 z rfl (p + 1) q r (by omega) rfl hm

private def cocycleLeftProduct (h : p + q = r) :
    Cocycle K L p →+ (CohomologyClass L M q →+ CohomologyClass K M r) where
  toFun x := descAddMonoidHom (cocycleRightProduct x h) (rightBoundary_product_zero x h)
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    obtain ⟨y, rfl⟩ := mk_surjective y
    change mk ((0 : Cocycle K L p).comp y h) = 0
    rw [← mk_zero K M r]
    apply congrArg mk
    apply Subtype.ext
    exact Cochain.zero_comp y.1 h
  map_add' x x' := by
    apply AddMonoidHom.ext
    intro y
    obtain ⟨y, rfl⟩ := mk_surjective y
    change mk ((x + x').comp y h) = mk (x.comp y h) + mk (x'.comp y h)
    rw [← mk_add]
    apply congrArg mk
    apply Subtype.ext
    exact Cochain.add_comp x.1 x'.1 y.1 h

private theorem leftBoundary_product_zero (h : p + q = r) :
    coboundaries K L p ≤ (cocycleLeftProduct (M := M) h).ker := by
  rintro ⟨x, hx⟩ ⟨m, hm, z, rfl⟩
  apply AddMonoidHom.ext
  intro y
  obtain ⟨y, rfl⟩ := mk_surjective y
  change mk ((⟨δ m p z, hx⟩ : Cocycle K L p).comp y h) = 0
  rw [mk_eq_zero_iff]
  refine ⟨m + q, by omega, q.negOnePow • (z.comp y.1 rfl), ?_⟩
  rw [δ_units_smul]
  simpa [smul_smul] using congrArg (fun t => q.negOnePow • t)
    (δ_comp z y.1 rfl p (q + 1) r (by omega) hm rfl)

/-- Hom-complex composition descends as an additive map in both variables. -/
def bilinearComp (h : p + q = r) :
    CohomologyClass K L p →+ (CohomologyClass L M q →+ CohomologyClass K M r) :=
  descAddMonoidHom (cocycleLeftProduct h) (leftBoundary_product_zero h)

/-- Composition of cohomology classes uses homogeneous cocycle composition. -/
def comp (x : CohomologyClass K L p) (y : CohomologyClass L M q) (h : p + q = r) :
    CohomologyClass K M r := bilinearComp h x y

/-- Products retain the chosen cocycle representatives. -/
@[simp]
theorem comp_mk (x : Cocycle K L p) (y : Cocycle L M q) (h : p + q = r) :
    (mk x).comp (mk y) h = mk (x.comp y h) := rfl

@[simp]
theorem comp_zero (x : CohomologyClass K L p) (h : p + q = r) :
    x.comp (0 : CohomologyClass L M q) h = 0 :=
  map_zero (bilinearComp h x)

@[simp]
theorem zero_comp (y : CohomologyClass L M q) (h : p + q = r) :
    (0 : CohomologyClass K L p).comp y h = 0 :=
  congrArg (fun f => f y) (map_zero (bilinearComp h))

@[simp]
theorem comp_add (x : CohomologyClass K L p) (y y' : CohomologyClass L M q)
    (h : p + q = r) :
    x.comp (y + y') h = x.comp y h + x.comp y' h := map_add (bilinearComp h x) y y'

@[simp]
theorem add_comp (x x' : CohomologyClass K L p) (y : CohomologyClass L M q)
    (h : p + q = r) :
    (x + x').comp y h = x.comp y h + x'.comp y h :=
  congrArg (fun f => f y) (map_add (bilinearComp h) x x')

/-- The product of cohomology classes is associative at the stated degrees. -/
theorem comp_assoc {a b c ab bc abc : ℤ}
    (x : CohomologyClass K L a) (y : CohomologyClass L M b) (z : CohomologyClass M N c)
    (hab : a + b = ab) (hbc : b + c = bc) (h : a + b + c = abc) :
    (x.comp y hab).comp z (by omega) = x.comp (y.comp z hbc) (by omega) := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨y, rfl⟩ := mk_surjective y
  obtain ⟨z, rfl⟩ := mk_surjective z
  simp only [comp_mk]
  apply congrArg mk
  apply Subtype.ext
  exact Cochain.comp_assoc x.1 y.1 z.1 hab hbc h

/-- Degree-zero complex maps act on classes by their original precomposition. -/
@[simp]
theorem mk_ofHom_comp (f : K ⟶ L) (y : Cocycle L M q) :
    (mk (Cocycle.ofHom f)).comp (mk y) (zero_add q) = mk (y.precomp f) := by
  rw [comp_mk]
  rfl

/-- Degree-zero complex maps act on classes by their original postcomposition. -/
@[simp]
theorem comp_mk_ofHom (x : Cocycle K L p) (g : L ⟶ M) :
    (mk x).comp (mk (Cocycle.ofHom g)) (add_zero p) = mk (x.postcomp g) := by
  rw [comp_mk]
  rfl

/-- Identity complex maps give the units for the homogeneous product. -/
@[simp]
theorem mk_id_comp (x : CohomologyClass K L p) :
    (mk (Cocycle.ofHom (𝟙 K))).comp x (zero_add p) = x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [mk_ofHom_comp]
  apply congrArg mk
  apply Subtype.ext
  ext i j hij
  simp [Cocycle.precomp, Cochain.zero_cochain_comp_v]

@[simp]
theorem comp_mk_id (x : CohomologyClass K L p) :
    x.comp (mk (Cocycle.ofHom (𝟙 L))) (add_zero p) = x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [comp_mk_ofHom]
  apply congrArg mk
  apply Subtype.ext
  ext i j hij
  simp [Cocycle.postcomp, Cochain.comp_zero_cochain_v]

end CohomologyClass
end Preadditive

section Derived

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {K L M : CochainComplex C ℤ} {p q r : ℤ}

namespace CohomologyClass

/-- The quotient product is sent to the same shifted composition in the
derived category, with the shift-add order determined by the second factor. -/
theorem toShiftedHom_comp (x : CohomologyClass K L p) (y : CohomologyClass L M q)
    (h : p + q = r) :
    (x.comp y h).toShiftedHom =
      ShiftedHom.comp x.toShiftedHom y.toShiftedHom (by omega) := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨y, rfl⟩ := mk_surjective y
  simp only [comp_mk, toShiftedHom_mk]
  have hc := congrArg (fun f => ShiftedHom.map f DerivedCategory.Q)
    (Cocycle.shiftedHomComp_equivHomShift_symm (c := r) y (Cocycle.equivHomShift.symm x) (by omega))
  simpa only [AddEquiv.apply_symm_apply, ShiftedHom.map_comp] using hc.symm

end CohomologyClass
end Derived

section Small

open CategoryTheory.Localization

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K K' L M : CochainComplex C ℤ} {p q r : ℤ}

namespace CohomologyClass

/-- Localizing a quotient product gives the same product of localized
shifted morphisms. -/
theorem toSmallShiftedHom_comp
    [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K L]
    [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ L M]
    [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K M]
    [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ M M]
    (x : CohomologyClass K L p) (y : CohomologyClass L M q) (h : p + q = r) :
    (x.comp y h).toSmallShiftedHom =
      SmallShiftedHom.comp x.toSmallShiftedHom y.toSmallShiftedHom (by omega) := by
  letI := HasDerivedCategory.standard C
  apply (SmallShiftedHom.equiv _ DerivedCategory.Q).injective
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨y, rfl⟩ := mk_surjective y
  simpa only [comp_mk, toSmallShiftedHom_mk, SmallShiftedHom.equiv_mk,
    SmallShiftedHom.equiv_comp] using toShiftedHom_comp (mk x) (mk y) h

/-- Localization of precomposition by a complex map retains that original
map as its degree-zero factor. -/
theorem toSmallShiftedHom_precomp
    [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K L]
    [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K' K]
    [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K' L]
    [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ L L]
    (f : K' ⟶ K) (x : Cocycle K L p) :
    (mk (x.precomp f)).toSmallShiftedHom =
      (SmallShiftedHom.mk₀ (HomologicalComplex.quasiIso C (.up ℤ)) 0 rfl f).comp
        (mk x).toSmallShiftedHom (add_zero p) := by
  letI := HasDerivedCategory.standard C
  apply (SmallShiftedHom.equiv _ DerivedCategory.Q).injective
  simp only [toSmallShiftedHom_mk, SmallShiftedHom.equiv_mk,
    SmallShiftedHom.equiv_comp, SmallShiftedHom.equiv_mk₀,
    Cocycle.equivHomShift_symm_precomp, ShiftedHom.mk₀_comp]
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]

end CohomologyClass
end Small

end CochainComplex.HomComplex
