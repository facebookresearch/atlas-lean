/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua, Avocado
-/
module

public import MathlibExt.Algebra.Homology.TwistingConvolutionLaws

/-!
# The canonical unit of graded convolution

The coalgebra counit followed by the algebra unit is the degree-zero convolution
unit. Its differential vanishes. Both unit laws use the original complex
unitors and native homogeneous tensor; no coaugmentation is specified.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C A : CochainComplex (ModuleCat R) ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable [MonObj A] [ComonObj C]

/-- The canonical degree-zero convolution unit, formed from counit and unit. -/
noncomputable def convOne : HomComplex.Cochain C A 0 :=
  (HomComplex.Cochain.ofHom (ComonObj.counit (X := C))).comp
    (HomComplex.Cochain.ofHom (MonObj.one (X := A))) (zero_add 0)

/-- The convolution unit is a closed degree-zero cochain. -/
theorem convOne_δ :
    HomComplex.δ 0 1 (convOne (R := R) (C := C) (A := A)) = 0 := by
  unfold convOne
  rw [← HomComplex.Cochain.ofHom_comp, HomComplex.δ_ofHom]

omit [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂] [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)] [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  X₁.HasTensor₄ObjExt X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  X₁.HasGoodTensor₁₂Tensor X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  X₁.HasGoodTensorTensor₂₃ X₂ X₃] [MonObj A] [ComonObj C] in
/-- Over a commutative ring R, let C,A be integer cochain complexes and z:C→A a cochain of degree a.
If a=b and r+b=s, the component of z regarded as a degree-b cochain is its C_r→A_s component
with r+a=s. This is the canonical transport along the equality of integer degrees. -/
private theorem cochain_cast_v {a b : ℤ} (hab : a = b)
    (z : HomComplex.Cochain C A a) (r s : ℤ) (hrs : r + b = s) :
    (cast (congrArg (HomComplex.Cochain C A) hab) z).v r s hrs =
      z.v r s (by omega) := by
  subst hab
  rfl

private theorem conv_tensor_v {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) (r s : ℤ) (hrs : r + (m + n) = s) :
    (conv f g).v r s hrs = (ComonObj.comul (X := C)).f r ≫
      (HomComplex.Cochain.tensor f g).v r s hrs ≫ (MonObj.mul (X := A)).f s := by
  unfold conv
  rw [HomComplex.Cochain.comp_v _ _ _ r s s hrs (add_zero s),
    HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) hrs,
    HomComplex.Cochain.ofHom_v, HomComplex.Cochain.ofHom_v, Category.assoc]

/-- Let R be a commutative ring and C a dg R-coalgebra, with integer grading. Assume all graded
tensor coproducts exist, tensoring preserves zero on both sides, tensoring commutes with the
coproducts used for reassociation, and fourfold summand inclusions determine maps. The
degree-zero cochains satisfy Δ_C≫(ε_C⊗id_C)=λ_C⁻¹:C→I⊗C, where ε_C:C→I is the counit, I the
tensor-unit complex concentrated in degree zero, and λ_C:I⊗C→C the left unitor. -/
private theorem ofHom_counit_slide :
    (HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
      (HomComplex.Cochain.ofHom (ComonObj.counit (X := C) ▷ C)) (zero_add 0) =
    HomComplex.Cochain.ofHom (λ_ C).inv := by
  have hC : ComonObj.comul (X := C) ≫ ComonObj.counit (X := C) ▷ C = (λ_ C).inv :=
    ComonObj.counit_comul C
  have hOf := congrArg HomComplex.Cochain.ofHom hC
  rw [HomComplex.Cochain.ofHom_comp] at hOf
  exact hOf

/-- Let R be a commutative ring and A a dg R-algebra, with integer grading. Assume all graded tensor
coproducts exist, tensoring preserves zero on both sides, tensoring commutes with the coproducts
used for reassociation, and fourfold summand inclusions determine maps. The degree-zero cochains
satisfy (η_A⊗id_A)≫μ_A=λ_A:I⊗A→A, where η_A:I→A is the algebra unit, I the tensor-unit complex
concentrated in degree zero, and λ_A the left unitor. -/
private theorem ofHom_one_slide :
    (HomComplex.Cochain.ofHom (MonObj.one (X := A) ▷ A)).comp
      (HomComplex.Cochain.ofHom (MonObj.mul (X := A))) (zero_add 0) =
    HomComplex.Cochain.ofHom (λ_ A).hom := by
  have hA : MonObj.one (X := A) ▷ A ≫ MonObj.mul (X := A) = (λ_ A).hom :=
    MonObj.one_mul A
  have hOf := congrArg HomComplex.Cochain.ofHom hA
  rw [HomComplex.Cochain.ofHom_comp] at hOf
  exact hOf

/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. Write e=ε_C≫η_A:C→A for the degree-zero cochain formed from the coalgebra counit
and algebra unit. For a degree-n cochain f:C→A, e⊗f=(ε_C⊗id_C)≫(η_A⊗(id_C≫f)) as degree-(0+n)
cochains C⊗C→A⊗A. The intermediate source is I⊗C, with I the tensor-unit complex concentrated in
degree zero. -/
private theorem tensor_convOne_middle_interchange {n : ℤ}
    (f : HomComplex.Cochain C A n) :
    HomComplex.Cochain.tensor (convOne (R := R) (C := C) (A := A)) f =
      ((HomComplex.Cochain.ofHom
        (HomologicalComplex.tensorHom (ComonObj.counit (X := C)) (𝟙 C))).comp
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (MonObj.one (X := A)))
          ((HomComplex.Cochain.ofHom (𝟙 C)).comp f (zero_add n)))
        (zero_add (0 + n))) := by
  have hConv : (convOne (R := R) (C := C) (A := A)) =
      (HomComplex.Cochain.ofHom (ComonObj.counit (X := C))).comp
        (HomComplex.Cochain.ofHom (MonObj.one (X := A))) (zero_add 0) := rfl
  have e_pre := HomComplex.Cochain.ofHom_tensorHom_comp_tensor
    (ComonObj.counit (X := C)) (𝟙 C)
    (HomComplex.Cochain.ofHom (MonObj.one (X := A))) f
  rw [← hConv] at e_pre
  have hid : ((HomComplex.Cochain.ofHom (𝟙 C)).comp f (zero_add n)) = f := by
    rw [HomComplex.Cochain.id_comp]
  rw [hid] at e_pre ⊢
  exact e_pre.symm

/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. Write e=ε_C≫η_A:C→A for the degree-zero cochain formed from the coalgebra counit
and algebra unit. For every homogeneous degree-n cochain f:C→A, e⋆f=f after identifying 0+n with
n. Convolution is f⋆g=μ_A(f⊗g)Δ_C; in e⊗f the only surviving first input index is zero, so its
Koszul sign is one. -/
theorem conv_one_left {n : ℤ} (f : HomComplex.Cochain C A n) :
    cast (congrArg (HomComplex.Cochain C A) (zero_add n))
      (conv (convOne (R := R) (C := C) (A := A)) f) = f := by
  apply HomComplex.Cochain.ext
  intro r s hrs
  have hMid := tensor_convOne_middle_interchange f
  simp only [HomComplex.Cochain.id_comp] at hMid
  have hMid_v := HomComplex.Cochain.congr_v hMid r s (by omega)
  have hPost := HomComplex.Cochain.tensor_comp_ofHom_tensorHom
    (HomComplex.Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)))) f
    (MonObj.one (X := A)) (𝟙 A)
  simp only [HomComplex.Cochain.id_comp, HomComplex.Cochain.comp_id] at hPost
  have hPost_v := HomComplex.Cochain.congr_v hPost r s (by omega)
  have hC_v := HomComplex.Cochain.congr_v (ofHom_counit_slide (C := C)) r r (add_zero r)
  have hA_v := HomComplex.Cochain.congr_v (ofHom_one_slide (A := A)) s s (add_zero s)
  have hUnit_v := HomComplex.Cochain.congr_v
    (HomComplex.Cochain.leftUnitor_inv_comp_tensor_ofHom_id_comp_leftUnitor f) r s hrs
  simp only [HomComplex.Cochain.comp_zero_cochain_v,
    HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v] at
      hMid_v hPost_v hC_v hA_v hUnit_v
  have hC : (ComonObj.comul (X := C)).f r ≫
      (HomologicalComplex.tensorHom (ComonObj.counit (X := C)) (𝟙 C)).f r =
      (HomologicalComplex.leftUnitor C).inv.f r := hC_v
  have hA : (HomologicalComplex.tensorHom (MonObj.one (X := A)) (𝟙 A)).f s ≫
      (MonObj.mul (X := A)).f s = (HomologicalComplex.leftUnitor A).hom.f s := hA_v
  rw [cochain_cast_v (zero_add n), conv_tensor_v, hMid_v, ← hPost_v]
  calc
    _ = ((ComonObj.comul (X := C)).f r ≫
          (HomologicalComplex.tensorHom (ComonObj.counit (X := C)) (𝟙 C)).f r) ≫
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)))) f).v
            r s (by omega) ≫
        ((HomologicalComplex.tensorHom (MonObj.one (X := A)) (𝟙 A)).f s ≫
          (MonObj.mul (X := A)).f s) := by simp only [Category.assoc]
    _ = (HomologicalComplex.leftUnitor C).inv.f r ≫
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)))) f).v
            r s (by omega) ≫ (HomologicalComplex.leftUnitor A).hom.f s := by rw [hC, hA]
    _ = f.v r s hrs := by simpa only [Category.assoc] using hUnit_v

/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. Write e=ε_C≫η_A:C→A for the degree-zero cochain formed from the coalgebra counit
and algebra unit. For a degree-n cochain f:C→A, f⊗e=(id_C⊗ε_C)≫((id_C≫f)⊗η_A) as degree-(n+0)
cochains C⊗C→A⊗A. The intermediate source is C⊗I, with I the tensor-unit complex concentrated in
degree zero. -/
private theorem tensor_f_convOne_middle_interchange {n : ℤ}
    (f : HomComplex.Cochain C A n) :
    HomComplex.Cochain.tensor f (convOne (R := R) (C := C) (A := A)) =
      ((HomComplex.Cochain.ofHom
        (HomologicalComplex.tensorHom (𝟙 C) (ComonObj.counit (X := C)))).comp
        (HomComplex.Cochain.tensor
          ((HomComplex.Cochain.ofHom (𝟙 C)).comp f (zero_add n))
          (HomComplex.Cochain.ofHom (MonObj.one (X := A))))
        (zero_add (n + 0))) := by
  have hConv : (convOne (R := R) (C := C) (A := A)) =
      (HomComplex.Cochain.ofHom (ComonObj.counit (X := C))).comp
        (HomComplex.Cochain.ofHom (MonObj.one (X := A))) (zero_add 0) := rfl
  have e_pre := HomComplex.Cochain.ofHom_tensorHom_comp_tensor
    (𝟙 C) (ComonObj.counit (X := C))
    f (HomComplex.Cochain.ofHom (MonObj.one (X := A)))
  rw [← hConv] at e_pre
  have hid : ((HomComplex.Cochain.ofHom (𝟙 C)).comp f (zero_add n)) = f := by
    rw [HomComplex.Cochain.id_comp]
  rw [hid] at e_pre ⊢
  exact e_pre.symm

/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. Write e=ε_C≫η_A:C→A for the degree-zero cochain formed from the coalgebra counit
and algebra unit. For every homogeneous degree-n cochain f:C→A, f⋆e=f after identifying n+0 with
n. Convolution is f⋆g=μ_A(f⊗g)Δ_C; the degree-zero right factor contributes Koszul sign one. -/
theorem conv_one_right {n : ℤ} (f : HomComplex.Cochain C A n) :
    cast (congrArg (HomComplex.Cochain C A) (add_zero n))
      (conv f (convOne (R := R) (C := C) (A := A))) = f := by
  apply HomComplex.Cochain.ext
  intro r s hrs
  have hMid := tensor_f_convOne_middle_interchange f
  simp only [HomComplex.Cochain.id_comp] at hMid
  have hMid_v := HomComplex.Cochain.congr_v hMid r s (by omega)
  have hPost := HomComplex.Cochain.tensor_comp_ofHom_tensorHom f
    (HomComplex.Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))))
    (𝟙 A) (MonObj.one (X := A))
  simp only [HomComplex.Cochain.id_comp, HomComplex.Cochain.comp_id] at hPost
  have hPost_v := HomComplex.Cochain.congr_v hPost r s (by omega)
  have hC : (ComonObj.comul (X := C)).f r ≫
      (HomologicalComplex.tensorHom (𝟙 C) (ComonObj.counit (X := C))).f r =
      (HomologicalComplex.rightUnitor C).inv.f r := by
    simpa only [HomologicalComplex.comp_f] using
      HomologicalComplex.congr_hom (ComonObj.comul_counit C) r
  have hA : (HomologicalComplex.tensorHom (𝟙 A) (MonObj.one (X := A))).f s ≫
      (MonObj.mul (X := A)).f s = (HomologicalComplex.rightUnitor A).hom.f s := by
    simpa only [HomologicalComplex.comp_f] using
      HomologicalComplex.congr_hom (MonObj.mul_one A) s
  have hUnit_v := HomComplex.Cochain.congr_v
    (HomComplex.Cochain.rightUnitor_inv_comp_tensor_ofHom_id_comp_rightUnitor f) r s hrs
  simp only [HomComplex.Cochain.comp_zero_cochain_v,
    HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v] at
      hMid_v hPost_v hUnit_v
  rw [cochain_cast_v (add_zero n), conv_tensor_v, hMid_v, ← hPost_v]
  calc
    _ = ((ComonObj.comul (X := C)).f r ≫
          (HomologicalComplex.tensorHom (𝟙 C) (ComonObj.counit (X := C))).f r) ≫
        (HomComplex.Cochain.tensor f
          (HomComplex.Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))))).v
            r s (by omega) ≫
        ((HomologicalComplex.tensorHom (𝟙 A) (MonObj.one (X := A))).f s ≫
          (MonObj.mul (X := A)).f s) := by simp only [Category.assoc]
    _ = (HomologicalComplex.rightUnitor C).inv.f r ≫
        (HomComplex.Cochain.tensor f
          (HomComplex.Cochain.ofHom (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))))).v
            r s (by omega) ≫ (HomologicalComplex.rightUnitor A).hom.f s := by rw [hC, hA]
    _ = f.v r s hrs := by simpa only [Category.assoc] using hUnit_v

end CochainComplex
