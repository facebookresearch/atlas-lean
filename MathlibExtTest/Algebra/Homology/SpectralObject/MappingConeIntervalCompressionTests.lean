/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import MathlibExt.Algebra.Homology.SpectralObject.IntervalKernelCokernelCompression
public import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# A nonzero connecting class in a native mapping-cone interval

The actual filtered diagram is `0 ⟶ A ⟶ cone(id_A)`, where `A` is the
integer module concentrated in degree zero. Mathlib's mapping-cone spectral
object and native homology functor supply its graded interval sequence.
Contractibility of the identity cone makes the actual connecting map from
degree `-1` to degree zero invertible.

The connecting class is formed through that earned inverse before decoding.
Its compressed kernel class has readout one, and the actual coefficient-three
spectral-object map gives nonzero readout three on the same class.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.ComposableArrows HomologicalComplex
open scoped ZeroObject

namespace MathlibExtTest.MappingConeIntervalCompression

attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- Integer modules are the coefficient category of the actual cone construction. -/
abbrev C := ModuleCat.{0} ℤ

/-- The original integer module carries the generator used by the reader. -/
abbrev M : C := ModuleCat.of ℤ ℤ

/-- The original input is the native single complex in degree zero. -/
abbrev A : CochainComplex C ℤ := (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M

/-- The second filtered input is the native identity mapping cone. -/
abbrev B : CochainComplex C ℤ := CochainComplex.mappingCone (𝟙 A)

/-- The first filtered input is the native zero complex. -/
abbrev Z : CochainComplex C ℤ := 0

/-- The first actual filtered arrow is zero. -/
def f : Z ⟶ A := 0

/-- The second actual filtered arrow is the native right inclusion into the identity cone. -/
def g : A ⟶ B := CochainComplex.mappingCone.inr (𝟙 A)

/-- The native quotient sends the filtered complexes to the homotopy category. -/
abbrev q := HomotopyCategory.quotient C (ComplexShape.up ℤ)

/-- Degree-zero homology has the native integer shift sequence. -/
abbrev H := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0

/-- The native mapping-cone spectral object is evaluated by native homology. -/
abbrev X : CategoryTheory.Abelian.SpectralObject C (CochainComplex C ℤ) :=
  (HomotopyCategory.spectralObjectMappingCone C).mapHomologicalFunctor H

/-- Every shifted native homology functor is additive. -/
local instance homologyShift_additive (n : ℤ) : (H.shift n).Additive := by
  change (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).Additive
  infer_instance

/-- The identity cone is zero in the homotopy category by its native distinguished triangle. -/
theorem identityCone_isZero : IsZero (q.obj B) := by
  change IsZero (CochainComplex.mappingCone.triangleh (𝟙 A)).obj₃
  exact Triangle.isZero₃_of_isIso₁ _
    (HomotopyCategory.mappingCone_triangleh_distinguished (𝟙 A)) (by
      change IsIso (q.map (𝟙 A))
      infer_instance)

/-- The total filtered interval cone is zero because both objects of its native triangle are zero. -/
theorem totalCone_isZero : IsZero (q.obj (CochainComplex.mappingCone (0 : Z ⟶ B))) := by
  change IsZero (CochainComplex.mappingCone.triangleh (0 : Z ⟶ B)).obj₃
  exact Triangle.isZero₃_of_isZero₁₂ _
    (HomotopyCategory.mappingCone_triangleh_distinguished (0 : Z ⟶ B))
    (Functor.map_isZero q (isZero_zero (CochainComplex C ℤ))) identityCone_isZero

/-- All homology groups of the actual total filtered interval vanish. -/
theorem totalInterval_isZero (n : ℤ) : IsZero ((X.H n).obj (mk₁ (f ≫ g))) := by
  change IsZero ((H.shift n).obj (q.obj (CochainComplex.mappingCone (f ≫ g))))
  rw [show f ≫ g = (0 : Z ⟶ B) by simp only [f, zero_comp]]
  exact Functor.map_isZero (H.shift n) totalCone_isZero

/-- The native right inclusion of the zero-source cone is invertible in the homotopy category. -/
local instance zeroConeInclusion_isIso : IsIso (q.map (CochainComplex.mappingCone.inr f)) := by
  change IsIso (CochainComplex.mappingCone.triangleh f).mor₂
  exact (Triangle.isZero₁_iff_isIso₂ _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).mp
      (Functor.map_isZero q (isZero_zero (CochainComplex C ℤ)))

/-- The target interval inclusion is the original native homology map. -/
def targetInclusion : H.obj (q.obj A) ⟶ (X.H 0).obj (mk₁ f) :=
  H.map (q.map (CochainComplex.mappingCone.inr f))

/-- Native homology preserves the earned zero-cone inclusion isomorphism. -/
local instance targetInclusion_isIso : IsIso targetInclusion := by
  change IsIso (H.map (q.map (CochainComplex.mappingCone.inr f)))
  infer_instance

/-- The original homotopy-category homology and single-complex chart decode to the integer module. -/
def originalChart : H.obj (q.obj A) ≅ M :=
  (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) 0).app A ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M

/-- The reader on the actual target interval uses its native inclusion inverse and original chart. -/
def targetChart : (X.H 0).obj (mk₁ f) ≅ M := (asIso targetInclusion).symm ≪≫ originalChart

/-- The actual native graded connecting map goes from degree minus one to degree zero. -/
abbrev d : (X.H (-1)).obj (mk₁ g) ⟶ (X.H 0).obj (mk₁ f) :=
  X.δ f g (-1) 0 (by decide)

/-- Vanishing of the two actual total-interval groups and native exactness make the connecting map invertible. -/
local instance connecting_isIso : IsIso d := by
  letI : Mono d :=
    (X.exact₃ f g (f ≫ g) rfl (-1) 0 (by decide)).mono_g
      ((totalInterval_isZero (-1)).eq_of_src _ _)
  letI : Epi d :=
    (X.exact₁ f g (f ≫ g) rfl (-1) 0 (by decide)).epi_f
      ((totalInterval_isZero 0).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi d

/-- The compressed row is the actual native graded interval window. -/
abbrev S := CategoryTheory.Abelian.SpectralObject.IntervalCompression.intervalCompressed
  (-1) 0 (by decide) f g X

/-- Native spectral-object exactness gives the actual compressed row's short exactness. -/
theorem interval_shortExact : S.ShortExact :=
  CategoryTheory.Abelian.SpectralObject.IntervalCompression.intervalCompressed_shortExact
    (-1) 0 (by decide) f g X

/-- The original kernel inclusion retains the actual connecting map. -/
@[reassoc]
theorem window_ι : S.g ≫ kernel.ι ((X.H 0).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)) = d :=
  CategoryTheory.Abelian.SpectralObject.IntervalCompression.intervalCompressed_ι
    (-1) 0 (by decide) f g X

/-- The connecting class is formed by the actual earned inverse before its integer readout. -/
def connectingClass : M ⟶ S.X₂ := targetChart.inv ≫ inv d

/-- The actual connecting class, connecting map and original reader give the identity integer arrow. -/
theorem connecting_read : connectingClass ≫ d ≫ targetChart.hom = 𝟙 M := by
  simp only [connectingClass, Category.assoc, IsIso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The connecting class is nonzero on the same original integer generator. -/
theorem connectingClass_ne_zero : connectingClass ≠ 0 := by
  intro h
  have hz : (0 : M ⟶ M) = 𝟙 M := by
    simpa only [h, zero_comp] using connecting_read
  have hx := ConcreteCategory.congr_hom hz (1 : ℤ)
  exact (by decide : (0 : ℤ) ≠ 1) hx

/-- The actual compressed kernel class uses the original window lift. -/
def kernelClass : M ⟶ S.X₃ := connectingClass ≫ S.g

/-- The original kernel inclusion and reader retain the identity integer readout. -/
theorem kernel_read : kernelClass ≫
    kernel.ι ((X.H 0).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)) ≫ targetChart.hom = 𝟙 M := by
  simp only [kernelClass, Category.assoc]
  rw [window_ι_assoc]
  exact connecting_read

/-- The kernel class is nonzero on the same original integer generator. -/
theorem kernelClass_ne_zero : kernelClass ≠ 0 := by
  intro h
  have hz : (0 : M ⟶ M) = 𝟙 M := by
    simpa only [h, zero_comp] using kernel_read
  have hx := ConcreteCategory.congr_hom hz (1 : ℤ)
  exact (by decide : (0 : ℤ) ≠ 1) hx

/-- Coefficient three is the original scalar map on every native graded interval functor. -/
def three : X ⟶ X where
  hom n := 3 • 𝟙 (X.H n)
  comm n₀ n₁ hn f' g' := by
    simp only [NatTrans.app_nsmul, NatTrans.id_app, comp_nsmul, nsmul_comp,
      Category.comp_id, Category.id_comp]

/-- The actual coefficient map induces the native compressed-window map. -/
def windowThree : S ⟶ S :=
  (CategoryTheory.Abelian.SpectralObject.IntervalCompression.compressionDiagramMap
    (-1) 0 (by decide) three).app (mk₂ f g)

/-- Its original middle component is the coefficient-three map on the native interval group. -/
theorem windowThree_middle : windowThree.τ₂ = (three.hom (-1)).app (mk₁ g) := rfl

/-- The original connecting-class reader retains coefficient three before decoding. -/
theorem connecting_read_three : connectingClass ≫ windowThree.τ₂ ≫ d ≫
    targetChart.hom = 3 • 𝟙 M := by
  rw [windowThree_middle]
  simp only [three, NatTrans.app_nsmul, NatTrans.id_app, comp_nsmul, nsmul_comp,
    Category.comp_id, Category.id_comp, Category.assoc]
  rw [connecting_read]

/-- The actual compressed kernel map retains the same coefficient-three arrow through its native inclusion. -/
theorem kernel_read_three : kernelClass ≫ windowThree.τ₃ ≫
    kernel.ι ((X.H 0).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)) ≫ targetChart.hom = 3 • 𝟙 M := by
  simp only [kernelClass, Category.assoc]
  rw [← windowThree.comm₂₃_assoc, window_ι_assoc]
  exact connecting_read_three

/-- The original integer generator has kernel-class readout one. -/
theorem kernel_read_one : (kernelClass ≫
    kernel.ι ((X.H 0).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)) ≫ targetChart.hom).hom 1 = (1 : ℤ) := by
  have h := ConcreteCategory.congr_hom kernel_read (1 : ℤ)
  simpa only [ModuleCat.id_apply] using h

/-- The same generator has actual coefficient-three kernel readout three. -/
theorem kernel_read_value_three : (kernelClass ≫ windowThree.τ₃ ≫
    kernel.ι ((X.H 0).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)) ≫ targetChart.hom).hom 1 = (3 : ℤ) := by
  have h := ConcreteCategory.congr_hom kernel_read_three (1 : ℤ)
  change _ = (3 : ℤ) at h
  exact h

/-- Coefficient three gives a nonzero action on the original compressed kernel class. -/
theorem kernelClass_three_ne_zero : kernelClass ≫ windowThree.τ₃ ≠ 0 := by
  intro h
  have hz : kernelClass ≫ windowThree.τ₃ ≫
      kernel.ι ((X.H 0).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)) ≫ targetChart.hom = 0 := by
    rw [← Category.assoc, ← Category.assoc, h, zero_comp, zero_comp]
  have hx := kernel_read_three
  rw [hz] at hx
  have hv := ConcreteCategory.congr_hom hx (1 : ℤ)
  exact (by decide : (0 : ℤ) ≠ 3) hv

/-- The actual kernel coefficient action is distinct from the identity on the nonzero original class. -/
theorem windowThree_kernel_ne_identity : windowThree.τ₃ ≠ 𝟙 S.X₃ := by
  intro h
  have hx := kernel_read_three
  rw [h, Category.id_comp, kernel_read] at hx
  have hv := ConcreteCategory.congr_hom hx (1 : ℤ)
  exact (by decide : (1 : ℤ) ≠ 3) hv

end MathlibExtTest.MappingConeIntervalCompression
