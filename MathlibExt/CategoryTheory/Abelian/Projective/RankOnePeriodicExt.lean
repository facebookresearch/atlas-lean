/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicCoordinates
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Coefficient cycles for a rank-one periodic projective resolution

The given native resolution and its original term charts identify positive
Ext representatives with coefficient values killed by the repeated scalar.
Native surjectivity and the native boundary criterion identify Ext with
the quotient by scalar multiples. The class map retains the original
projective-resolution extMk representative.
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

/-- Coefficient values in the native kernel of multiplication by the scalar. -/
abbrev cycles (M : ModuleCat.{u} R) : AddSubgroup M :=
  (LinearMap.lsmul R M a).toAddMonoidHom.ker

theorem cycles_units_smul_val (M : ModuleCat.{u} R) (s : ℤˣ) (x : cycles a M) :
    (s • x).val = s • x.val := by
  change (cycles a M).subtype (s • x) = s • (cycles a M).subtype x
  simp only [Units.smul_def, map_zsmul]

@[simp] theorem freeMap_zero (M : ModuleCat.{u} R) : freeMap M 0 = 0 := by
  ext r
  exact smul_zero r

theorem freeMap_add (M : ModuleCat.{u} R) (x y : M) :
    freeMap M (x + y) = freeMap M x + freeMap M y := by
  ext r
  exact smul_add r x y

/-- Bundle the native free-term value map with its original additive laws. -/
def freeMapAddHom (M : ModuleCat.{u} R) : M →+ (regular R ⟶ M) where
  toFun := freeMap M
  map_zero' := freeMap_zero M
  map_add' := freeMap_add M

theorem freeMap_units_smul (M : ModuleCat.{u} R) (s : ℤˣ) (x : M) :
    freeMap M (s • x) = s • freeMap M x := by
  change freeMapAddHom M (s • x) = s • freeMapAddHom M x
  simp only [Units.smul_def, map_zsmul]

/-- Original scalar multiples lie in the coefficient kernel by the derived square-zero law. -/
def boundary (M : ModuleCat.{u} R) : M →+ cycles a M where
  toFun y := ⟨a • y, by
    change a • (a • y) = 0
    rw [← mul_smul, scalar_squared P a e he, zero_smul]⟩
  map_zero' := by apply Subtype.ext; exact smul_zero a
  map_add' x y := by apply Subtype.ext; exact smul_add a x y

abbrev boundaries (M : ModuleCat.{u} R) : AddSubgroup (cycles a M) :=
  (boundary P a e he M).range

/-- Original coefficient cycles give closed original projective-resolution terms. -/
theorem term_closed (M : ModuleCat.{u} R) (n : ℕ) (x : M) (hx : a • x = 0) :
    P.complex.d (n + 1) n ≫ ((e n).hom ≫ freeMap M x) = 0 := by
  rw [← Category.assoc, he n, Category.assoc, scalarMap_freeMap, hx, freeMap_zero,
    comp_zero]

/-- The class of an original coefficient cycle is the native projective-resolution extMk. -/
def positiveClass (M : ModuleCat.{u} R) (n : ℕ) (x : cycles a M) :
    Ext.{w} A M (n + 1) :=
  P.extMk ((e (n + 1)).hom ≫ freeMap M x.val) (n + 2) rfl
    (term_closed P a e he M (n + 1) x.val x.property)

/-- The native boundary criterion reads exactly the original scalar multiples. -/
theorem positiveClass_eq_zero_iff (M : ModuleCat.{u} R) (n : ℕ) (x : cycles a M) :
    positiveClass P a e he M n x = 0 ↔ ∃ y : M, a • y = x.val := by
  rw [positiveClass, P.extMk_eq_zero_iff _ _ _ _ n rfl]
  constructor
  · rintro ⟨g, hg⟩
    let f : regular R ⟶ M := (e n).inv ≫ g
    let y : M := f (1 : R)
    have hg' : g = (e n).hom ≫ freeMap M y := by
      rw [← freeMap_eq M f]
      simp only [f, Category.assoc, Iso.hom_inv_id_assoc]
    rw [hg', ← Category.assoc, he n, Category.assoc, scalarMap_freeMap] at hg
    have h := ConcreteCategory.congr_hom ((cancel_epi (e (n + 1)).hom).1 hg) (1 : R)
    exact ⟨y, by simpa only [freeMap_one] using h⟩
  · rintro ⟨y, hy⟩
    refine ⟨(e n).hom ≫ freeMap M y, ?_⟩
    rw [← Category.assoc, he n, Category.assoc, scalarMap_freeMap, hy]

/-- The additive class map retains the original coefficient cycles. -/
def positiveClassMap (M : ModuleCat.{u} R) (n : ℕ) :
    cycles a M →+ Ext.{w} A M (n + 1) where
  toFun := positiveClass P a e he M n
  map_zero' := by
    simp only [positiveClass, AddSubgroup.coe_zero, freeMap_zero, comp_zero, P.extMk_zero]
  map_add' x y := by
    simpa only [positiveClass, AddSubgroup.coe_add, freeMap_add, Preadditive.comp_add] using
      (P.add_extMk ((e (n + 1)).hom ≫ freeMap M x.val)
        ((e (n + 1)).hom ≫ freeMap M y.val) (n + 2) rfl
        (term_closed P a e he M (n + 1) x.val x.property)
        (term_closed P a e he M (n + 1) y.val y.property)).symm

theorem positiveClass_units_smul (M : ModuleCat.{u} R) (n : ℕ) (s : ℤˣ)
    (x : cycles a M) : positiveClass P a e he M n (s • x) =
      s • positiveClass P a e he M n x := by
  change positiveClassMap P a e he M n (s • x) =
    s • positiveClassMap P a e he M n x
  simp only [Units.smul_def, map_zsmul]

/-- The boundary subgroup is the same in every positive degree, as proved by native extMk. -/
theorem positiveClass_eq_iff (M : ModuleCat.{u} R) (n m : ℕ) (x y : cycles a M) :
    positiveClass P a e he M n x = positiveClass P a e he M n y ↔
      positiveClass P a e he M m x = positiveClass P a e he M m y := by
  have hn : (positiveClass P a e he M n x = positiveClass P a e he M n y) ↔
      ∃ z : M, a • z = (x - y).val := by
    change positiveClassMap P a e he M n x = positiveClassMap P a e he M n y ↔ _
    rw [← sub_eq_zero, ← map_sub]
    exact positiveClass_eq_zero_iff P a e he M n (x - y)
  have hm : (positiveClass P a e he M m x = positiveClass P a e he M m y) ↔
      ∃ z : M, a • z = (x - y).val := by
    change positiveClassMap P a e he M m x = positiveClassMap P a e he M m y ↔ _
    rw [← sub_eq_zero, ← map_sub]
    exact positiveClass_eq_zero_iff P a e he M m (x - y)
  exact hn.trans hm.symm

/-- Native extMk surjectivity gives an original coefficient cycle for every positive class. -/
theorem positiveClass_surjective (M : ModuleCat.{u} R) (n : ℕ) :
    Function.Surjective (positiveClass P a e he M n) := by
  intro α
  obtain ⟨g, hg, hα⟩ := P.extMk_surjective α (n + 2) rfl
  let f : regular R ⟶ M := (e (n + 1)).inv ≫ g
  let x : M := f (1 : R)
  have hfree : f = freeMap M x := freeMap_eq M f
  have h₀ : scalarMap a ≫ f = 0 := by
    apply (cancel_epi (e (n + 2)).hom).1
    rw [comp_zero, ← Category.assoc, ← he (n + 1)]
    simpa only [f, Category.assoc, Iso.hom_inv_id_assoc] using hg
  rw [hfree, scalarMap_freeMap] at h₀
  have hx : a • x = 0 := by
    simpa only [freeMap_one] using ConcreteCategory.congr_hom h₀ (1 : R)
  have hterm : (e (n + 1)).hom ≫ freeMap M x = g := by
    rw [← hfree]
    simp only [f, Category.assoc, Iso.hom_inv_id_assoc]
  refine ⟨⟨x, hx⟩, ?_⟩
  change P.extMk ((e (n + 1)).hom ≫ freeMap M x) (n + 2) rfl _ = α
  rw [hterm]
  exact hα

/-- The original scalar boundary subgroup is the exact class-map kernel. -/
theorem positiveClassMap_ker (M : ModuleCat.{u} R) (n : ℕ) :
    (positiveClassMap P a e he M n).ker = boundaries P a e he M := by
  apply AddSubgroup.ext
  intro x
  change positiveClass P a e he M n x = 0 ↔ ∃ y : M, boundary P a e he M y = x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (positiveClass_eq_zero_iff P a e he M n x).1 hx
    exact ⟨y, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact (positiveClass_eq_zero_iff P a e he M n _).2 ⟨y, rfl⟩

/-- The original coefficient kernel modulo scalar multiples computes native positive Ext. -/
def positiveExtQuotientEquiv (M : ModuleCat.{u} R) (n : ℕ) :
    cycles a M ⧸ boundaries P a e he M ≃+ Ext.{w} A M (n + 1) :=
  (QuotientAddGroup.quotientAddEquivOfEq (positiveClassMap_ker P a e he M n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (positiveClassMap P a e he M n)
      (positiveClass_surjective P a e he M n))

@[simp]
theorem positiveExtQuotientEquiv_mk (M : ModuleCat.{u} R) (n : ℕ) (x : cycles a M) :
    positiveExtQuotientEquiv P a e he M n (QuotientAddGroup.mk x) =
      positiveClass P a e he M n x := by
  simp only [positiveExtQuotientEquiv, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

/-- Coefficients annihilated by the scalar are original coefficient cycles. -/
def annihilatedCyclesMap (M : ModuleCat.{u} R) (hM : ∀ x : M, a • x = 0) :
    M →+ cycles a M where
  toFun x := ⟨x, hM x⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- The original class map on an annihilated coefficient module. -/
def annihilatedClassMap (M : ModuleCat.{u} R) (hM : ∀ x : M, a • x = 0) (n : ℕ) :
    M →+ Ext.{w} A M (n + 1) :=
  (positiveClassMap P a e he M n).comp (annihilatedCyclesMap a M hM)

theorem annihilatedClassMap_eq_zero_iff (M : ModuleCat.{u} R)
    (hM : ∀ x : M, a • x = 0) (n : ℕ) (x : M) :
    annihilatedClassMap P a e he M hM n x = 0 ↔ x = 0 := by
  change positiveClass P a e he M n ⟨x, hM x⟩ = 0 ↔ x = 0
  rw [positiveClass_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact hy.symm.trans (hM y)
  · rintro rfl
    exact ⟨0, smul_zero a⟩

theorem annihilatedClassMap_injective (M : ModuleCat.{u} R)
    (hM : ∀ x : M, a • x = 0) (n : ℕ) :
    Function.Injective (annihilatedClassMap P a e he M hM n) := by
  intro x y h
  have hz : annihilatedClassMap P a e he M hM n (x - y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((annihilatedClassMap_eq_zero_iff P a e he M hM n (x - y)).1 hz)

theorem annihilatedClassMap_surjective (M : ModuleCat.{u} R)
    (hM : ∀ x : M, a • x = 0) (n : ℕ) :
    Function.Surjective (annihilatedClassMap P a e he M hM n) := by
  intro α
  obtain ⟨x, hx⟩ := positiveClass_surjective P a e he M n α
  refine ⟨x.val, ?_⟩
  change positiveClass P a e he M n ⟨x.val, hM x.val⟩ = α
  have h : (⟨x.val, hM x.val⟩ : cycles a M) = x := Subtype.ext rfl
  rw [h]
  exact hx

/-- Annihilation removes the actual boundary subgroup; the computed map is therefore bijective. -/
def annihilatedExtEquiv (M : ModuleCat.{u} R) (hM : ∀ x : M, a • x = 0) (n : ℕ) :
    M ≃+ Ext.{w} A M (n + 1) :=
  AddEquiv.ofBijective (annihilatedClassMap P a e he M hM n)
    ⟨annihilatedClassMap_injective P a e he M hM n,
      annihilatedClassMap_surjective P a e he M hM n⟩

/-- Actual coefficient maps act on the original native coefficient-cycle representatives. -/
theorem positiveClass_coefficient {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (n : ℕ) (x : cycles a M) :
    (positiveClass P a e he M n x).comp (Ext.mk₀ f) (add_zero (n + 1)) =
      positiveClass P a e he N n ⟨f x.val, by
        change a • f x.val = 0
        rw [← f.hom.map_smul, show a • x.val = 0 from x.property]
        exact f.hom.map_zero⟩ := by
  simpa only [positiveClass, Category.assoc, freeMap_postcomp] using
    P.extMk_comp_mk₀ ((e (n + 1)).hom ≫ freeMap M x.val) (n + 2) rfl
      (term_closed P a e he M (n + 1) x.val x.property) f

/-- Exactness in the actual source free terms forces positive Ext into the regular module
to zero. -/
theorem ext_regular_eq_zero (n : ℕ) (α : Ext.{w} A (regular R) (n + 1)) : α = 0 := by
  obtain ⟨x, hx⟩ := positiveClass_surjective P a e he (regular R) n α
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (scalarMap_exact P a e he) x.val x.property
  rw [← hx]
  apply (positiveClass_eq_zero_iff P a e he (regular R) n x).2
  exact ⟨y, by simpa only [scalarMap_apply, smul_eq_mul] using hy⟩

end CategoryTheory.ProjectiveResolution.RankOnePeriodic
