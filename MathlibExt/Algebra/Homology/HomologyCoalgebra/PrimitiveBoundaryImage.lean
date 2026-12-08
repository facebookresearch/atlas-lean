/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.PrimitiveBoundaryCoalgebra
public import MathlibExt.Algebra.Homology.HomologyKernelConnectingObstruction

/-!
# The actual image quotient of the dg primitive equation

Two native tensor-coordinate functionals detect g⊗g and y⊗z. They prove
that the original equation-image map is split monic. The original
two-coordinate quotient map is epimorphic by the native degreewise disk
functional. Thus its native kernel sequence, rather than an epimorphy
assumption on the full tensor-valued equation, supplies the connecting
obstruction.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample

local notation "U" => unitComplex
local notation "K" => object

def groupTensorCoordinate : K ⊗ K ⟶ U := (counit ⊗ₘ counit) ≫ (λ_ U).hom
def wordTensorCoordinate : K ⊗ K ⟶ U := (yFunctional ⊗ₘ zFunctional) ≫ (λ_ U).hom

/-- The two actual tensor coordinates supply the image retraction. -/
def equationRetraction : K ⊗ K ⟶ U ⊞ U :=
  biprod.lift groupTensorCoordinate wordTensorCoordinate

@[reassoc (attr := simp)]
theorem equationImage_inl : (biprod.inl : U ⟶ U ⊞ U) ≫ equationImage =
    (λ_ U).inv ≫ (g ⊗ₘ g) := by
  change biprod.inl ≫ biprod.desc _ _ = _
  simp

@[reassoc (attr := simp)]
theorem equationImage_inr : (biprod.inr : U ⟶ U ⊞ U) ≫ equationImage =
    (λ_ U).inv ≫ (y ⊗ₘ z) := by
  change biprod.inr ≫ biprod.desc _ _ = _
  simp

private theorem pair_group_group : (λ_ U).inv ≫ (g ⊗ₘ g) ≫ groupTensorCoordinate = 𝟙 U := by
  rw [groupTensorCoordinate, tensorHom_comp_tensorHom_assoc, g_counit, g_counit]
  simp
private theorem pair_word_group : (λ_ U).inv ≫ (y ⊗ₘ z) ≫ groupTensorCoordinate = 0 := by
  rw [groupTensorCoordinate, tensorHom_comp_tensorHom_assoc, y_counit, z_counit]
  simp
private theorem pair_group_word : (λ_ U).inv ≫ (g ⊗ₘ g) ≫ wordTensorCoordinate = 0 := by
  rw [wordTensorCoordinate, tensorHom_comp_tensorHom_assoc, g_yFunctional, g_zFunctional]
  simp
private theorem pair_word_word : (λ_ U).inv ≫ (y ⊗ₘ z) ≫ wordTensorCoordinate = 𝟙 U := by
  rw [wordTensorCoordinate, tensorHom_comp_tensorHom_assoc, y_yFunctional, z_zFunctional]
  simp

/-- The original two-coordinate image is genuinely a split subcomplex of the tensor complex. -/
theorem equationImage_retraction : equationImage ≫ equationRetraction = 𝟙 (U ⊞ U) := by
  apply biprod.hom_ext <;> apply biprod.hom_ext'
  all_goals simp only [Category.assoc, equationRetraction, biprod.lift_fst_assoc,
    biprod.lift_snd_assoc, equationImage_inl_assoc, equationImage_inr_assoc,
    pair_group_group, pair_word_group, pair_group_word, pair_word_word,
    Category.id_comp, biprod.inl_fst, biprod.inr_fst, biprod.inl_snd, biprod.inr_snd]

instance equationImage_isSplitMono : IsSplitMono equationImage :=
  ⟨⟨⟨equationRetraction, equationImage_retraction⟩⟩⟩

/-- The actual primitive equation quotient is a native epimorphism of cochains. -/
instance equationQuotient_epi : Epi equationQuotient := by
  let s : SplitEpi (-(biprod.fst : vertices ⟶ U)) := {
    section_ := -(biprod.inl : U ⟶ vertices)
    id := by simp [Preadditive.neg_comp, Preadditive.comp_neg] }
  letI : IsSplitEpi (-(biprod.fst : vertices ⟶ U)) := ⟨⟨s⟩⟩
  have h : equationQuotient = biprod.map (-(biprod.fst : vertices ⟶ U)) diskFunctional := by
    apply biprod.hom_ext <;> simp [equationQuotient, counit, wordFunctional, Preadditive.comp_neg]
  rw [h]
  infer_instance

/-- Actual split tensor detection identifies the two native kernel complexes. -/
def primitiveKernelToQuotientKernel : kernel (ComonObj.primitiveEquation K g) ≅
    kernel equationQuotient :=
  kernelIsoOfEq primitiveEquation_factor ≪≫ kernelCompMono equationQuotient equationImage

/-- The actual epimorphic quotient supplies its native short exact kernel sequence. -/
def quotientKernelShortExact : (KernelConnectingObstruction.sequence equationQuotient).ShortExact :=
  KernelConnectingObstruction.shortExact equationQuotient

end HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample
