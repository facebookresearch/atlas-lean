/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionNaturalEndExtProducts
public import MathlibExtTest.Algebra.Homology.ZModFourPeriodicExtTests

/-!
# Actual natural coefficient maps of the original ZMod4 periodic resolution

Scalar two and three are natural transformations of the native identity
functor on modules over `ZMod 4`. The native original-resolution maps
retain their actual term values. Scalar two is nonzero in every free term
but has zero residue base and an earned native homotopy to zero. Scalar
three differs from identity in every term but has identity residue base
and an earned homotopy to identity. Native Ext actions detect the same
zero and identity on the original nonzero positive classes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ProjectiveResolution
open MathlibExtTest.ZModFourPeriodic

attribute [local instance] MathlibExtTest.ZModFourPeriodic.residueAlgebra
  MathlibExtTest.ZModFourPeriodic.nativeHasExt

namespace MathlibExtTest.ZModFourNaturalCoefficient

abbrev C := ModuleCat.{0} R

/-- The native scalar action gives an actual natural transformation of the identity functor. -/
def scalarTransformation (a : R) : 𝟭 C ⟶ 𝟭 C := a • 𝟙 (𝟭 C)

@[simp] theorem scalarTransformation_apply (a : R) (M : C) (x : M) :
    (scalarTransformation a).app M x = a • x := rfl

@[simp] theorem scalarTransformation_zero : scalarTransformation 0 = 0 := by
  simp only [scalarTransformation, zero_smul]

@[simp] theorem scalarTransformation_one : scalarTransformation 1 = 𝟙 (𝟭 C) := by
  simp only [scalarTransformation, one_smul]

/-- Actual native coefficient composition retains the product of the two original scalars. -/
theorem scalarTransformation_comp (a b : R) :
    scalarTransformation a ≫ scalarTransformation b = scalarTransformation (a * b) := by
  apply NatTrans.ext
  intro M
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change b • (a • x) = (a * b) • x
  rw [smul_smul, mul_comm b a]

/-- The original scalar-two natural coefficient has square zero. -/
theorem scalarTransformation_two_squared : scalarTransformation 2 ≫ scalarTransformation 2 = 0 := by
  rw [scalarTransformation_comp, show (2 : R) * 2 = 0 by decide, scalarTransformation_zero]

/-- The original scalar-three natural coefficient is an actual involution. -/
theorem scalarTransformation_three_squared :
    scalarTransformation 3 ≫ scalarTransformation 3 = 𝟙 (𝟭 C) := by
  rw [scalarTransformation_comp, show (3 : R) * 3 = 1 by decide, scalarTransformation_one]

/-- The actual scalar-three coefficient is a computed natural automorphism. -/
def scalarThreeIso : 𝟭 C ≅ 𝟭 C where
  hom := scalarTransformation 3
  inv := scalarTransformation 3
  hom_inv_id := scalarTransformation_three_squared
  inv_hom_id := scalarTransformation_three_squared

/-- The actual regular-module component is the original published scalar map. -/
theorem scalarTransformation_regular (a : R) :
    (scalarTransformation a).app regular = scale a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The actual residue component reads the original ring reduction. -/
theorem scalarTransformation_residue (a : R) :
    (scalarTransformation a).app residue = coefficient (reduction a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem two_ne_zero : (2 : R) ≠ 0 := by decide
theorem three_ne_one : (3 : R) ≠ 1 := by decide
@[simp] theorem reduction_three : reduction (3 : R) = 1 := by decide

/-- Scalar two is an actual nonzero natural coefficient transformation. -/
theorem scalarTransformation_two_ne_zero : scalarTransformation 2 ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom (congrArg (fun τ => τ.app regular) h) (1 : R)
  change (2 : R) * 1 = 0 at hv
  rw [mul_one] at hv
  exact two_ne_zero hv

/-- Scalar three is an actual coefficient transformation different from identity. -/
theorem scalarTransformation_three_ne_id : scalarTransformation 3 ≠ 𝟙 (𝟭 C) := by
  intro h
  have hv := ConcreteCategory.congr_hom (congrArg (fun τ => τ.app regular) h) (1 : R)
  change (3 : R) * 1 = 1 at hv
  rw [mul_one] at hv
  exact three_ne_one hv

/-- Native identity transport gives the actual map on the original published resolution. -/
def generatedHom (a : R) : ProjectiveResolution.Hom resolution resolution
    (coefficient (reduction a)) :=
  (originalEndHom resolution (scalarTransformation a)).cast (scalarTransformation_residue a)

@[simp] theorem generatedHom_hom (a : R) :
    (generatedHom a).hom = (originalEndHom resolution (scalarTransformation a)).hom := rfl

/-- The original cochain map is the native scalar multiple of the original identity complex map. -/
theorem generatedHom_hom_smul (a : R) : (generatedHom a).hom = a • 𝟙 resolution.complex := by
  rw [generatedHom_hom]
  change (originalEndHom resolution (a • 𝟙 (𝟭 C))).hom = a • 𝟙 resolution.complex
  rw [originalEndHom_smul_hom, originalEndHom_id_hom]

/-- Each actual original term is the actual natural coefficient component. -/
theorem generatedHom_f (a : R) (n : ℕ) :
    (generatedHom a).hom.f n = (scalarTransformation a).app (resolution.complex.X n) := by
  rw [generatedHom_hom, originalEndHom_f]

/-- The native original term chart retains the actual original scalar. -/
@[reassoc]
theorem generatedHom_component (a : R) (n : ℕ) :
    (generatedHom a).hom.f n ≫ (termIso n).hom = (termIso n).hom ≫ scale a := by
  rw [generatedHom_f]
  simpa only [Functor.id_map, scalarTransformation_regular] using
    ((scalarTransformation a).naturality (termIso n).hom).symm

/-- Every original free term reads its actual coefficient at the original unit. -/
theorem generatedHom_read_unit (a : R) (n : ℕ) :
    (termIso n).hom ((generatedHom a).hom.f n ((termIso n).inv (1 : R))) = a := by
  have e := ConcreteCategory.congr_hom (termIso n).inv_hom_id (1 : R)
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at e
  have h := ConcreteCategory.congr_hom (generatedHom_component a n)
    ((termIso n).inv (1 : R))
  simpa only [ModuleCat.comp_apply, scale_apply, e, mul_one] using h

/-- Scalar two remains nonzero in every actual original free term. -/
theorem generatedHom_two_f_ne_zero (n : ℕ) : (generatedHom 2).hom.f n ≠ 0 := by
  intro h
  have hr := generatedHom_read_unit 2 n
  rw [h] at hr
  exact two_ne_zero (by simpa only [ModuleCat.zero_apply, map_zero] using hr.symm)

/-- Scalar three remains different from identity in every actual original free term. -/
theorem generatedHom_three_f_ne_id (n : ℕ) :
    (generatedHom 3).hom.f n ≠ 𝟙 (resolution.complex.X n) := by
  intro h
  have hr := generatedHom_read_unit 3 n
  rw [h, ModuleCat.id_apply] at hr
  have e := ConcreteCategory.congr_hom (termIso n).inv_hom_id (1 : R)
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at e
  rw [e] at hr
  exact three_ne_one hr.symm

/-- The generated original maps compose by the actual native coefficient composition. -/
theorem generatedHom_comp (a b : R) :
    (generatedHom a).hom ≫ (generatedHom b).hom = (generatedHom (a * b)).hom := by
  rw [generatedHom_hom, generatedHom_hom, generatedHom_hom,
    ← originalEndHom_comp_hom, scalarTransformation_comp]

@[simp] theorem generatedHom_zero_hom : (generatedHom 0).hom = 0 := by
  rw [generatedHom_hom, scalarTransformation_zero, originalEndHom_zero_hom]

@[simp] theorem generatedHom_one_hom : (generatedHom 1).hom = 𝟙 resolution.complex := by
  rw [generatedHom_hom, scalarTransformation_one, originalEndHom_id_hom]

/-- The actual nonzero scalar-two map has square zero before any homotopy quotient. -/
theorem generatedHom_two_squared : (generatedHom 2).hom ≫ (generatedHom 2).hom = 0 := by
  rw [generatedHom_comp, show (2 : R) * 2 = 0 by decide, generatedHom_zero_hom]

/-- The actual nonidentity scalar-three map is an involution before any homotopy quotient. -/
theorem generatedHom_three_squared :
    (generatedHom 3).hom ≫ (generatedHom 3).hom = 𝟙 resolution.complex := by
  rw [generatedHom_comp, show (3 : R) * 3 = 1 by decide, generatedHom_one_hom]

/-- The actual scalar-three cochain map is a computed automorphism of the original complex. -/
def generatedThreeIso : resolution.complex ≅ resolution.complex where
  hom := (generatedHom 3).hom
  inv := (generatedHom 3).hom
  hom_inv_id := generatedHom_three_squared
  inv_hom_id := generatedHom_three_squared

/-- The original nonidentity automorphism is identity plus the actual nilpotent scalar-two map. -/
theorem generatedHom_three_eq_id_add_two :
    (generatedHom 3).hom = 𝟙 resolution.complex + (generatedHom 2).hom := by
  rw [generatedHom_hom_smul, generatedHom_hom_smul,
    show (3 : R) = 1 + 2 by decide, add_smul, one_smul]

/-- The nonzero nilpotent cochain map is not monic in the original complex category. -/
theorem generatedHom_two_not_mono : ¬ Mono (generatedHom 2).hom := by
  intro h
  letI := h
  have hmap : (generatedHom 2).hom = 0 :=
    (cancel_mono (generatedHom 2).hom).1 (by rw [generatedHom_two_squared, zero_comp])
  have hf := congrArg (fun f : resolution.complex ⟶ resolution.complex => f.f 0) hmap
  exact generatedHom_two_f_ne_zero 0 (by simpa only [HomologicalComplex.zero_f] using hf)

/-- The nonzero nilpotent cochain map is not epic in the original complex category. -/
theorem generatedHom_two_not_epi : ¬ Epi (generatedHom 2).hom := by
  intro h
  letI := h
  have hmap : (generatedHom 2).hom = 0 :=
    (cancel_epi (generatedHom 2).hom).1 (by rw [generatedHom_two_squared, comp_zero])
  have hf := congrArg (fun f : resolution.complex ⟶ resolution.complex => f.f 0) hmap
  exact generatedHom_two_f_ne_zero 0 (by simpa only [HomologicalComplex.zero_f] using hf)

/-- Native augmentation comparison relates the new generated map to the original published map. -/
def generatedHomotopy (a : R) : Homotopy (generatedHom a).hom (resolutionHom a).hom :=
  ProjectiveResolution.liftHomotopy (coefficient (reduction a)) _ _
    (generatedHom a).hom_comp_π (resolutionHom a).hom_comp_π

/-- Native comparison earns the zero homotopy from the actual zero residue base. -/
def generatedHomotopyTwoZero : Homotopy (generatedHom 2).hom 0 := by
  let φ := (generatedHom 2).cast (by rw [reduction_two, coefficient_zero])
  let ψ := originalEndHom resolution (0 : 𝟭 C ⟶ 𝟭 C)
  have h := ProjectiveResolution.liftHomotopy (0 : residue ⟶ residue) φ.hom ψ.hom
    φ.hom_comp_π ψ.hom_comp_π
  simpa only [φ, ψ, ProjectiveResolution.Hom.cast_hom, originalEndHom_zero_hom] using h

/-- Native comparison earns the identity homotopy from the actual identity residue base. -/
def generatedHomotopyThreeIdentity : Homotopy (generatedHom 3).hom (𝟙 resolution.complex) := by
  let φ := (generatedHom 3).cast (by rw [reduction_three, coefficient_one])
  let ψ := ProjectiveResolution.Hom.id resolution
  have h := ProjectiveResolution.liftHomotopy (𝟙 residue) φ.hom ψ.hom
    φ.hom_comp_π ψ.hom_comp_π
  simpa only [φ, ψ, ProjectiveResolution.Hom.cast_hom, ProjectiveResolution.Hom.id_hom] using h

/-- Native quotient maps retain the actual earned zero homotopy. -/
theorem generatedHom_two_quotient :
    (HomotopyCategory.quotient C _).map (generatedHom 2).hom = 0 := by
  have h := HomotopyCategory.eq_of_homotopy _ _ generatedHomotopyTwoZero
  simpa only [Functor.map_zero] using h

/-- Native quotient maps retain the actual earned identity homotopy. -/
theorem generatedHom_three_quotient :
    (HomotopyCategory.quotient C _).map (generatedHom 3).hom = 𝟙 _ := by
  have h := HomotopyCategory.eq_of_homotopy _ _ generatedHomotopyThreeIdentity
  simpa only [Functor.map_id] using h

/-- The computed original cochain automorphism becomes identity in the native homotopy category. -/
theorem generatedThreeIso_quotient :
    (HomotopyCategory.quotient C _).mapIso generatedThreeIso =
      Iso.refl ((HomotopyCategory.quotient C _).obj resolution.complex) := by
  apply Iso.ext
  change (HomotopyCategory.quotient C _).map (generatedHom 3).hom = 𝟙 _
  exact generatedHom_three_quotient

/-- The actual original cochain map gives the published native residue-source Ext action. -/
theorem generatedHom_chainExtAction (a : R) (n : ℕ) (α : Ext.{0} residue residue n) :
    chainExtAction resolution resolution (generatedHom a).hom residue n α =
      (Ext.mk₀ (coefficient (reduction a))).comp α (zero_add n) :=
  chainExtAction_of_hom resolution resolution (generatedHom a) n α

/-- The nonzero actual scalar-two map acts by zero on every original native Ext degree. -/
theorem generatedHom_two_chainExtAction (n : ℕ) (α : Ext.{0} residue residue n) :
    chainExtAction resolution resolution (generatedHom 2).hom residue n α = 0 := by
  rw [generatedHom_chainExtAction, reduction_two, coefficient_zero]
  simp only [Ext.mk₀_zero, Ext.zero_comp]

/-- The nonidentity actual scalar-three map acts by identity on every native Ext degree. -/
theorem generatedHom_three_chainExtAction (n : ℕ) (α : Ext.{0} residue residue n) :
    chainExtAction resolution resolution (generatedHom 3).hom residue n α = α := by
  rw [generatedHom_chainExtAction, reduction_three, coefficient_one, Ext.mk₀_id_comp]

/-- The original nonzero positive unit class is killed by the actual generated scalar-two map. -/
theorem generatedHom_two_positiveClass (n : ℕ) :
    chainExtAction resolution resolution (generatedHom 2).hom residue (n + 1)
      (positiveClass n 1) = 0 := generatedHom_two_chainExtAction _ _

/-- The original nonzero positive unit class is fixed by the nonidentity scalar-three map. -/
theorem generatedHom_three_positiveClass (n : ℕ) :
    chainExtAction resolution resolution (generatedHom 3).hom residue (n + 1)
      (positiveClass n 1) = positiveClass n 1 := generatedHom_three_chainExtAction _ _

/-- Native scalar-two coefficient postcomposition also kills the original nonzero positive class. -/
theorem coefficient_two_positiveClass (n : ℕ) :
    (positiveClass n 1).comp (Ext.mk₀ ((scalarTransformation 2).app residue))
        (add_zero (n + 1)) = 0 := by
  rw [scalarTransformation_residue, reduction_two, coefficient_zero]
  simp only [Ext.mk₀_zero, Ext.comp_zero]

/-- Native scalar-three coefficient postcomposition fixes the original nonzero positive class. -/
theorem coefficient_three_positiveClass (n : ℕ) :
    (positiveClass n 1).comp (Ext.mk₀ ((scalarTransformation 3).app residue))
        (add_zero (n + 1)) = positiveClass n 1 := by
  rw [scalarTransformation_residue, reduction_three, coefficient_one, Ext.comp_mk₀_id]

/-- The native natural coefficient action balances the actual original higher product. -/
theorem generatedHom_product (a : R) (p q t : ℕ) (h : p + q = t)
    (α : Ext.{0} residue residue p) (β : Ext.{0} residue residue q) :
    chainExtAction resolution resolution (generatedHom a).hom residue t (α.comp β h) =
      α.comp (chainExtAction resolution resolution (generatedHom a).hom residue q β) h := by
  simpa only [generatedHom_hom] using originalEndHom_chainExtAction_product
    resolution resolution (scalarTransformation a) p q t h α β

example : scalarTransformation 2 ≠ 0 := scalarTransformation_two_ne_zero
example : scalarTransformation 3 ≠ 𝟙 (𝟭 C) := scalarTransformation_three_ne_id
example (n : ℕ) : (generatedHom 2).hom.f n ≠ 0 := generatedHom_two_f_ne_zero n
example (n : ℕ) : (generatedHom 3).hom.f n ≠ 𝟙 _ := generatedHom_three_f_ne_id n
example : Nonempty (Homotopy (generatedHom 2).hom 0) := ⟨generatedHomotopyTwoZero⟩
example : Nonempty (Homotopy (generatedHom 3).hom (𝟙 _)) := ⟨generatedHomotopyThreeIdentity⟩
example : (generatedHom 2).hom ≫ (generatedHom 2).hom = 0 := generatedHom_two_squared
example : (generatedHom 3).hom ≫ (generatedHom 3).hom = 𝟙 _ := generatedHom_three_squared
example : ¬ Mono (generatedHom 2).hom := generatedHom_two_not_mono
example : ¬ Epi (generatedHom 2).hom := generatedHom_two_not_epi
example : (HomotopyCategory.quotient C _).mapIso generatedThreeIso = Iso.refl _ :=
  generatedThreeIso_quotient
example (n : ℕ) : positiveClass n 1 ≠ 0 := positiveClass_one_ne_zero n
example (n : ℕ) : chainExtAction resolution resolution (generatedHom 2).hom residue (n + 1)
    (positiveClass n 1) = 0 := generatedHom_two_positiveClass n
example (n : ℕ) : chainExtAction resolution resolution (generatedHom 3).hom residue (n + 1)
    (positiveClass n 1) = positiveClass n 1 := generatedHom_three_positiveClass n
example : ¬ Module.Flat R residue := residue_not_flat

end MathlibExtTest.ZModFourNaturalCoefficient
