/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexSingleSourceModule
public import MathlibExt.RingTheory.DifferentialGraded.TwistingCochain

/-!
# Products in the original regular single-source coordinates

The native regular single source is the tensor unit complex. Its original
left-unitor inverse sends one to the original tensor of ones. For any
complex multiplication map, the scalar coordinate of its coproduct/tensor/
multiplication composite is the corresponding original term multiplication.

The multiplication map need not be unital; this formula applies to the
actual augmentation-kernel multiplication as well as a genuine monoid
object. The convolution specialization uses only the existing canonical
tensor-unit comonoid and the original multiplication of the target.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace CochainComplex.HomComplex.Cochain

universe u

variable (R : Type u) [CommRing R]
variable [∀ (X Y : GradedObject ℤ (ModuleCat.{u} R)), GradedObject.HasTensor X Y]
variable [∀ (X : ModuleCat.{u} R), PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
  ((curriedTensor (ModuleCat.{u} R)).obj X)]
variable [∀ (X : ModuleCat.{u} R), PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
  ((curriedTensor (ModuleCat.{u} R)).flip.obj X)]
variable [∀ (W X Y Z : GradedObject ℤ (ModuleCat.{u} R)),
  GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ (X Y Z : GradedObject ℤ (ModuleCat.{u} R)),
  GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ (X Y Z : GradedObject ℤ (ModuleCat.{u} R)),
  GradedObject.HasGoodTensorTensor₂₃ X Y Z]

local notation "U₀" => ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) 0).obj
  (ModuleCat.of R R))
local notation "e₀" => (singleObjXSelf (.up ℤ) 0 (ModuleCat.of R R))

/-- The actual tensor-unit coproduct sends the original regular-source
element one to its original tensor square. -/
theorem singleSource_leftUnitor_inv_f :
    ((λ_ U₀).inv.f 0).hom (e₀.inv.hom (1 : R)) =
      (ιTensorObj U₀ U₀ 0 0 0 rfl).hom
        (e₀.inv.hom (1 : R) ⊗ₜ[R] e₀.inv.hom (1 : R)) := by
  have hInv : (HomologicalComplex.leftUnitor U₀).inv.f 0 =
      (HomologicalComplex.leftUnitor' U₀).inv 0 := rfl
  simp only [hInv, HomologicalComplex.leftUnitor'_inv] <;> rfl

/-- For an arbitrary multiplication map, the scalar coordinate of the
original unit-source composite is its original term multiplication. No
monoid structure on its source or target is required. -/
theorem singleSourceTermLinearEquiv_unitProduct
    {A B D : CochainComplex (ModuleCat.{u} R) ℤ} (μ : A ⊗ B ⟶ D) {m n : ℤ}
    (f : Cochain U₀ A m) (g : Cochain U₀ B n) :
    singleSourceTermLinearEquiv R D (m + n)
        (((ofHom ((λ_ U₀).inv)).comp (tensor f g) (zero_add (m + n))).comp
          (ofHom μ) (add_zero (m + n))) =
      (μ.f (m + n)).hom ((ιTensorObj A B m n (m + n) rfl).hom
        (singleSourceTermLinearEquiv R A m f ⊗ₜ[R] singleSourceTermLinearEquiv R B n g)) := by
  have hTensor : ιTensorObj U₀ U₀ 0 0 0 rfl ≫ (tensor f g).v 0 (m + n) (zero_add _) =
      (f.v 0 m (zero_add m) ⊗ₘ g.v 0 n (zero_add n)) ≫
        ιTensorObj A B m n (m + n) rfl := by
    rw [tensor_v, HomologicalComplex.ι_mapBifunctorDesc]
    simp only [mul_zero, Int.negOnePow_zero, one_smul, zero_add]
  have hv := ConcreteCategory.congr_hom hTensor
    (e₀.inv.hom (1 : R) ⊗ₜ[R] e₀.inv.hom (1 : R))
  change ((tensor f g).v 0 (m + n) (zero_add _)).hom
      ((ιTensorObj U₀ U₀ 0 0 0 rfl).hom
        (e₀.inv.hom (1 : R) ⊗ₜ[R] e₀.inv.hom (1 : R))) =
    (ιTensorObj A B m n (m + n) rfl).hom
      (singleSourceTermLinearEquiv R A m f ⊗ₜ[R] singleSourceTermLinearEquiv R B n g) at hv
  rw [singleSourceTermLinearEquiv_apply, singleSourceTermIntLinearEquiv_apply,
    comp_zero_cochain_v, zero_cochain_comp_v, ofHom_v, ofHom_v]
  change (μ.f (m + n)).hom
      (((tensor f g).v 0 (m + n) (zero_add _)).hom
        (((λ_ U₀).inv.f 0).hom (e₀.inv.hom (1 : R)))) = _
  rw [singleSource_leftUnitor_inv_f, hv]

/-- This is exactly the existing native tensor-unit comonoid, on the
definitionally identical regular single source. -/
local instance regularSingleSourceComon : ComonObj U₀ := by
  change ComonObj (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))
  exact ComonObj.instTensorUnit (CochainComplex (ModuleCat.{u} R) ℤ)

/-- A genuine target monoid's convolution has the original term product
in regular single-source coordinates, with every integer degree retained. -/
theorem singleSourceTermLinearEquiv_conv
    {A : CochainComplex (ModuleCat.{u} R) ℤ} [MonObj A] {m n : ℤ}
    (f : Cochain U₀ A m) (g : Cochain U₀ A n) :
    singleSourceTermLinearEquiv R A (m + n) (conv f g) =
      ((MonObj.mul (X := A)).f (m + n)).hom ((ιTensorObj A A m n (m + n) rfl).hom
        (singleSourceTermLinearEquiv R A m f ⊗ₜ[R] singleSourceTermLinearEquiv R A n g)) :=
  singleSourceTermLinearEquiv_unitProduct R (MonObj.mul (X := A)) f g

/-- The original monoid-unit cochain has its original term-zero unit
coordinate; no separately defined convolution-unit model is needed. -/
theorem singleSourceTermLinearEquiv_one
    (A : CochainComplex (ModuleCat.{u} R) ℤ) [MonObj A] :
    singleSourceTermLinearEquiv R A 0 (ofHom (MonObj.one (X := A))) =
      ((MonObj.one (X := A)).f 0).hom (e₀.inv.hom (1 : R)) := by
  rw [singleSourceTermLinearEquiv_apply, singleSourceTermIntLinearEquiv_apply, ofHom_v]

end CochainComplex.HomComplex.Cochain
