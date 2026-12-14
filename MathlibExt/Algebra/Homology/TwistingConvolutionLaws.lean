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

public import MathlibExt.RingTheory.DifferentialGraded.TwistingCochain
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.ComplexShapeSigns
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Comon_


/-!
# Associativity, bilinearity and differentiation of graded convolution

Convolution uses the original coalgebra coproduct, homogeneous tensor and algebra
multiplication. Its two associations agree after identifying the integer total
degree, and its Hom differential satisfies the signed Leibniz law. No augmented
twisting cochain is needed for these identities.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C A : CochainComplex (ModuleCat R) ℤ}

/-- Over a commutative ring R, let f:X₁→Y₁ and g:X₂→Y₂ be R-linear maps. Tensoring respects negation
in the left factor: (-f)⊗g=-(f⊗g) as maps X₁⊗X₂→Y₁⊗Y₂. -/
private lemma neg_tensorHom_left {X₁ Y₁ X₂ Y₂ : ModuleCat R}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : ((-f) ⊗ₘ g) = -((f ⊗ₘ g)) := by
  have h : ((-f) ⊗ₘ g) + ((f ⊗ₘ g)) = 0 := by
    rw [← MonoidalPreadditive.add_tensor, neg_add_cancel,
      MonoidalPreadditive.zero_tensor]
  exact eq_neg_of_add_eq_zero_left h

/-- Over a commutative ring R, let f:X₁→Y₁ and g:X₂→Y₂ be R-linear maps. Tensoring respects negation
in the right factor: f⊗(-g)=-(f⊗g) as maps X₁⊗X₂→Y₁⊗Y₂. -/
private lemma neg_tensorHom_right {X₁ Y₁ X₂ Y₂ : ModuleCat R}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : ((f ⊗ₘ (-g))) = -((f ⊗ₘ g)) := by
  have h : ((f ⊗ₘ (-g))) + ((f ⊗ₘ g)) = 0 := by
    rw [← MonoidalPreadditive.tensor_add, neg_add_cancel,
      MonoidalPreadditive.tensor_zero]
  exact eq_neg_of_add_eq_zero_left h

/-- Over a commutative ring R, let f:X₁→Y₁ and g:X₂→Y₂ be R-linear maps. For any integer unit k∈ℤˣ,
(k•f)⊗g=k•(f⊗g) as maps X₁⊗X₂→Y₁⊗Y₂. -/
private lemma tensorHom_units_smul_left {X₁ Y₁ X₂ Y₂ : ModuleCat R} (k : ℤˣ)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : ((k • f) ⊗ₘ g) = k • (f ⊗ₘ g) := by
  rcases Int.units_eq_one_or k with rfl | rfl
  · simp only [one_smul]
  · simp only [Units.neg_smul, one_smul, neg_tensorHom_left]

/-- Over a commutative ring R, let f:X₁→Y₁ and g:X₂→Y₂ be R-linear maps. For any integer unit k∈ℤˣ,
f⊗(k•g)=k•(f⊗g) as maps X₁⊗X₂→Y₁⊗Y₂. -/
private lemma tensorHom_units_smul_right {X₁ Y₁ X₂ Y₂ : ModuleCat R} (k : ℤˣ)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : ((f ⊗ₘ (k • g))) = k • (f ⊗ₘ g) := by
  rcases Int.units_eq_one_or k with rfl | rfl
  · simp only [one_smul]
  · simp only [Units.neg_smul, one_smul, neg_tensorHom_right]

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

/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. For |f|=m and |g|=n, convolution f⋆g=μ_A(f⊗g)Δ_C satisfies δ(f⋆g)=(δf)⋆g+(-1)^m
f⋆(δg). Both convolution terms on the right are composites through Δ_C and μ_A, identified in
degree m+n+1 from degrees (m+1)+n and m+(n+1). The tensor sign is (-1)^{np} on left input degree
p. -/
theorem conv_leibniz {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) :
    HomComplex.δ (m + n) (m + n + 1) (conv f g) =
      (((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.tensor (HomComplex.δ m (m + 1) f) g)
        (by omega : (0 : ℤ) + (m + 1 + n) = m + n + 1)).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := A)))
        (by omega : (m + n + 1) + 0 = m + n + 1)) +
      m.negOnePow • ((((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.tensor f (HomComplex.δ n (n + 1) g))
        (by omega : (0 : ℤ) + (m + (n + 1)) = m + n + 1)).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := A)))
        (by omega : (m + n + 1) + 0 = m + n + 1))) := by
  unfold conv
  rw [HomComplex.δ_comp (n₁ := m + n) (n₂ := 0) (n₁₂ := m + n) _ _
    (add_zero (m + n)) (m + n + 1) 1 (m + n + 1) rfl rfl (zero_add 1)]
  simp only [HomComplex.δ_ofHom, HomComplex.Cochain.comp_zero, zero_add,
    Int.negOnePow_zero, one_smul]
  rw [HomComplex.δ_comp (n₁ := 0) (n₂ := m + n) (n₁₂ := m + n) _ _
    (zero_add (m + n)) 1 (m + n + 1) (m + n + 1) rfl (zero_add 1) rfl]
  simp only [HomComplex.δ_ofHom, HomComplex.Cochain.zero_comp, smul_zero,
    add_zero]
  apply HomComplex.Cochain.ext
  intro r s hrs
  rw [HomComplex.Cochain.comp_v _ _ _ r s s (by omega) (add_zero s),
    HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) hrs]
  rw [HomComplex.Cochain.tensor_δ_v f g r s hrs]
  simp only [HomComplex.Cochain.add_v, HomComplex.Cochain.units_smul_v]
  rw [HomComplex.Cochain.comp_v _ _ _ r s s (by omega) (add_zero s),
    HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) (by omega),
    HomComplex.Cochain.comp_v _ _ _ r s s (by omega) (add_zero s),
    HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) (by omega)]
  simp only [HomComplex.Cochain.tensor_v, HomComplex.Cochain.ofHom_v,
    Preadditive.comp_add, Preadditive.add_comp,
    Linear.comp_units_smul, Linear.units_smul_comp]


omit [MonObj A] [ComonObj C] [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)] [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  X₁.HasTensor₄ObjExt X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  X₁.HasGoodTensor₁₂Tensor X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  X₁.HasGoodTensorTensor₂₃ X₂ X₃] in
/-- Over a commutative ring R, let C,A be integer cochain complexes of R-modules. Assume all graded
tensor coproducts exist, tensoring preserves zero on both sides, tensoring commutes with the
coproducts used for reassociation, and fourfold summand inclusions determine maps. For |f|=m,
|g|=n and k∈ℤˣ, (k•f)⊗g=k•(f⊗g) in degree m+n. Tensoring uses (-1)^{np} on a left input degree
p, which commutes with k. -/
private theorem tensorCochain_smul_left {m n : ℤ} (k : ℤˣ)
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    HomComplex.Cochain.tensor (k • f) g = k • HomComplex.Cochain.tensor f g := by
  apply HomComplex.Cochain.ext
  intro r s hrs
  rw [HomComplex.Cochain.tensor_v, HomComplex.Cochain.units_smul_v,
    HomComplex.Cochain.tensor_v]
  apply HomologicalComplex.mapBifunctor.hom_ext (c := ComplexShape.up ℤ)
  intro i₁ i₂ hh
  have hcomm : ∀ (Z : (C.X i₁ ⊗ C.X i₂) ⟶ (HomologicalComplex.tensorObj A A).X s),
      (n * i₁).negOnePow • (k • Z) = k • ((n * i₁).negOnePow • Z) := by
    intro Z
    rw [smul_smul, smul_smul, mul_comm ((n * i₁).negOnePow) k]
  simp only [HomologicalComplex.ι_mapBifunctorDesc,
    HomComplex.Cochain.units_smul_v, tensorHom_units_smul_left,
    Linear.units_smul_comp, Linear.comp_units_smul, hcomm]

omit [MonObj A] [ComonObj C] [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)] [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  X₁.HasTensor₄ObjExt X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  X₁.HasGoodTensor₁₂Tensor X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  X₁.HasGoodTensorTensor₂₃ X₂ X₃] in
/-- Over a commutative ring R, let C,A be integer cochain complexes of R-modules. Assume all graded
tensor coproducts exist, tensoring preserves zero on both sides, tensoring commutes with the
coproducts used for reassociation, and fourfold summand inclusions determine maps. For |f|=m,
|g|=n and k∈ℤˣ, f⊗(k•g)=k•(f⊗g) in degree m+n. Tensoring uses (-1)^{np} on a left input degree
p, which commutes with k. -/
private theorem tensorCochain_smul_right {m n : ℤ} (k : ℤˣ)
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    HomComplex.Cochain.tensor f (k • g) = k • HomComplex.Cochain.tensor f g := by
  apply HomComplex.Cochain.ext
  intro r s hrs
  rw [HomComplex.Cochain.tensor_v, HomComplex.Cochain.units_smul_v,
    HomComplex.Cochain.tensor_v]
  apply HomologicalComplex.mapBifunctor.hom_ext (c := ComplexShape.up ℤ)
  intro i₁ i₂ hh
  have hcomm : ∀ (Z : (C.X i₁ ⊗ C.X i₂) ⟶ (HomologicalComplex.tensorObj A A).X s),
      (n * i₁).negOnePow • (k • Z) = k • ((n * i₁).negOnePow • Z) := by
    intro Z
    rw [smul_smul, smul_smul, mul_comm ((n * i₁).negOnePow) k]
  simp only [HomologicalComplex.ι_mapBifunctorDesc,
    HomComplex.Cochain.units_smul_v, tensorHom_units_smul_right,
    Linear.units_smul_comp, Linear.comp_units_smul, hcomm]

/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. For f₁,f₂:C→A of degree m and g:C→A of degree n, (f₁+f₂)⋆g=f₁⋆g+f₂⋆g in degree
m+n, where f⋆g=μ_A(f⊗g)Δ_C and the tensor has sign (-1)^{np} on left input degree p. -/
theorem conv_add_left {m n : ℤ} (f₁ f₂ : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) :
    conv (f₁ + f₂) g = conv f₁ g + conv f₂ g := by
  unfold conv
  rw [HomComplex.Cochain.tensor_add_left, HomComplex.Cochain.comp_add,
    HomComplex.Cochain.add_comp]

/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. For f:C→A of degree m and g₁,g₂:C→A of degree n, f⋆(g₁+g₂)=f⋆g₁+f⋆g₂ in degree
m+n, where f⋆g=μ_A(f⊗g)Δ_C and the tensor has sign (-1)^{np} on left input degree p. -/
theorem conv_add_right {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g₁ g₂ : HomComplex.Cochain C A n) :
    conv f (g₁ + g₂) = conv f g₁ + conv f g₂ := by
  unfold conv
  rw [HomComplex.Cochain.tensor_add_right, HomComplex.Cochain.comp_add,
    HomComplex.Cochain.add_comp]

/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. For |f|=m, |g|=n and k∈ℤˣ, (k•f)⋆g=k•(f⋆g) in degree m+n, where ⋆=μ_A(-⊗-)Δ_C.
The tensor contributes (-1)^{np} on left input degree p. -/
theorem conv_smul_left {m n : ℤ} (k : ℤˣ)
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    conv (k • f) g = k • conv f g := by
  unfold conv
  rw [tensorCochain_smul_left, HomComplex.Cochain.comp_units_smul,
    HomComplex.Cochain.units_smul_comp]

/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. For |f|=m, |g|=n and k∈ℤˣ, f⋆(k•g)=k•(f⋆g) in degree m+n, where ⋆=μ_A(-⊗-)Δ_C.
The tensor contributes (-1)^{np} on left input degree p. -/
theorem conv_smul_right {m n : ℤ} (k : ℤˣ)
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n) :
    conv f (k • g) = k • conv f g := by
  unfold conv
  rw [tensorCochain_smul_right, HomComplex.Cochain.comp_units_smul,
    HomComplex.Cochain.units_smul_comp]

/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. For cochains f:C→A and g:C→A of integer degrees m,n, f⋆g is Δ_C≫(f⊗g)≫μ_A as a
degree-(m+n) cochain C→A. The tensor on input degrees p,q contributes (-1)^{np}. -/
private theorem conv_eq {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g : HomComplex.Cochain C A n) :
    conv f g =
    ((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
      (HomComplex.Cochain.tensor f g) (zero_add (m + n))).comp
    (HomComplex.Cochain.ofHom (MonObj.mul (X := A))) (add_zero (m + n)) := by
  unfold conv
  rfl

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

/-- For arbitrary integers m,n,k,r,s, the equality r+((m+n)+k)=s implies r+(m+(n+k))=s. Thus the two
associations of three homogeneous cochain degrees have the same source and target indices. -/
private theorem conv_assoc_v_degree {m n p r s : ℤ}
    (hrs : r + ((m + n) + p) = s) : r + (m + (n + p)) = s := by
  omega

/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. For |f|=m, |g|=n and |h|=k, (f⋆g)⊗h=(Δ_C⊗id_C)≫((f⊗g)⊗h)≫(μ_A⊗id_A) in degree
(m+n)+k. The degree-zero outer maps and the homogeneous tensor components carry the same Koszul
signs as the convolution tensor. -/
private theorem tensor_conv_factor_left {m n p : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n)
    (h : HomComplex.Cochain C A p) :
    HomComplex.Cochain.tensor (conv f g) h =
      (((HomComplex.Cochain.ofHom
        (HomologicalComplex.tensorHom (ComonObj.comul (X := C)) (𝟙 C))).comp
        (HomComplex.Cochain.tensor (HomComplex.Cochain.tensor f g) h)
        (zero_add ((m + n) + p))).comp
        (HomComplex.Cochain.ofHom
          (HomologicalComplex.tensorHom (MonObj.mul (X := A)) (𝟙 A)))
        (add_zero ((m + n) + p))) := by
  have e_pre := HomComplex.Cochain.ofHom_tensorHom_comp_tensor
    (ComonObj.comul (X := C)) (𝟙 C)
    (HomComplex.Cochain.tensor f g) h
  rw [HomComplex.Cochain.id_comp] at e_pre
  have e_post := HomComplex.Cochain.tensor_comp_ofHom_tensorHom
    ((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
      (HomComplex.Cochain.tensor f g) (zero_add (m + n))) h
    (MonObj.mul (X := A)) (𝟙 A)
  rw [HomComplex.Cochain.comp_id] at e_post
  have e_conv := (conv_eq f g).symm
  rw [e_pre, e_post, e_conv]

/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. For |f|=m, |g|=n and |h|=k, f⊗(g⋆h)=(id_C⊗Δ_C)≫(f⊗(g⊗h))≫(id_A⊗μ_A) in degree
m+(n+k). The degree-zero outer maps and the homogeneous tensor components carry the same Koszul
signs as the convolution tensor. -/
private theorem tensor_conv_factor_right {m n p : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n)
    (h : HomComplex.Cochain C A p) :
    HomComplex.Cochain.tensor f (conv g h) =
      (((HomComplex.Cochain.ofHom
        (HomologicalComplex.tensorHom (𝟙 C) (ComonObj.comul (X := C)))).comp
        (HomComplex.Cochain.tensor f (HomComplex.Cochain.tensor g h))
        (zero_add (m + (n + p)))).comp
        (HomComplex.Cochain.ofHom
          (HomologicalComplex.tensorHom (𝟙 A) (MonObj.mul (X := A))))
        (add_zero (m + (n + p)))) := by
  have e_pre := HomComplex.Cochain.ofHom_tensorHom_comp_tensor
    (𝟙 C) (ComonObj.comul (X := C))
    f (HomComplex.Cochain.tensor g h)
  rw [HomComplex.Cochain.id_comp] at e_pre
  have e_post := HomComplex.Cochain.tensor_comp_ofHom_tensorHom
    f ((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
      (HomComplex.Cochain.tensor g h) (zero_add (n + p)))
    (𝟙 A) (MonObj.mul (X := A))
  rw [HomComplex.Cochain.comp_id] at e_post
  have e_conv := (conv_eq g h).symm
  rw [e_pre, e_post, e_conv]

/-- Let R be a commutative ring and C a dg R-coalgebra, with integer grading. Assume all graded
tensor coproducts exist, tensoring preserves zero on both sides, tensoring commutes with the
coproducts used for reassociation, and fourfold summand inclusions determine maps. The
degree-zero cochains of the structure maps satisfy Δ_C≫(id_C⊗Δ_C)=Δ_C≫(Δ_C⊗id_C)≫α_C. Here
α_C:(C⊗C)⊗C→C⊗(C⊗C) is the complex associator. -/
private theorem ofHom_comul_slide :
    (HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
      (HomComplex.Cochain.ofHom (C ◁ ComonObj.comul (X := C))) (zero_add 0) =
    (HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
      ((HomComplex.Cochain.ofHom (ComonObj.comul (X := C) ▷ C)).comp
        (HomComplex.Cochain.ofHom (α_ C C C).hom) (zero_add 0))
      (zero_add 0) := by
  have hC : ComonObj.comul (X := C) ≫ C ◁ ComonObj.comul (X := C) =
      ComonObj.comul (X := C) ≫ (ComonObj.comul (X := C) ▷ C) ≫ (α_ C C C).hom :=
    ComonObj.comul_assoc C
  have hOf := congrArg HomComplex.Cochain.ofHom hC
  rw [HomComplex.Cochain.ofHom_comp] at hOf
  rw [HomComplex.Cochain.ofHom_comp] at hOf
  rw [HomComplex.Cochain.ofHom_comp] at hOf
  exact hOf

/-- Let R be a commutative ring and A a dg R-algebra, with integer grading. Assume all graded tensor
coproducts exist, tensoring preserves zero on both sides, tensoring commutes with the coproducts
used for reassociation, and fourfold summand inclusions determine maps. The degree-zero cochains
of the structure maps satisfy (μ_A⊗id_A)≫μ_A=α_A≫(id_A⊗μ_A)≫μ_A. Here α_A:(A⊗A)⊗A→A⊗(A⊗A) is the
complex associator. -/
private theorem ofHom_mul_slide :
    (HomComplex.Cochain.ofHom (MonObj.mul (X := A) ▷ A)).comp
      (HomComplex.Cochain.ofHom (MonObj.mul (X := A))) (zero_add 0) =
    (HomComplex.Cochain.ofHom (α_ A A A).hom).comp
      ((HomComplex.Cochain.ofHom (A ◁ MonObj.mul (X := A))).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := A))) (zero_add 0))
      (zero_add 0) := by
  have hA : (MonObj.mul (X := A) ▷ A) ≫ MonObj.mul (X := A) =
      (α_ A A A).hom ≫ (A ◁ MonObj.mul (X := A)) ≫ MonObj.mul (X := A) :=
    MonObj.mul_assoc A
  have hOf := congrArg HomComplex.Cochain.ofHom hA
  rw [HomComplex.Cochain.ofHom_comp] at hOf
  rw [HomComplex.Cochain.ofHom_comp] at hOf
  rw [HomComplex.Cochain.ofHom_comp] at hOf
  exact hOf


/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. For |f|=m, |g|=n, |h|=k and r+((m+n)+k)=s, the C_r→A_s components of
Δ_C≫(Δ_C⊗id_C)≫((f⊗g)⊗h)≫(μ_A⊗id_A)≫μ_A and Δ_C≫(id_C⊗Δ_C)≫(f⊗(g⊗h))≫(id_A⊗μ_A)≫μ_A are equal.
Their integer degrees are identified by associativity of addition. -/
private theorem conv_assoc_hmid_middle_v {m n p r s : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n)
    (h : HomComplex.Cochain C A p)
    (hrs : r + ((m + n) + p) = s) :
    (((((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
      (HomComplex.Cochain.ofHom (ComonObj.comul (X := C) ▷ C)) (zero_add 0)).comp
      (HomComplex.Cochain.tensor (HomComplex.Cochain.tensor f g) h)
      (zero_add ((m + n) + p))).comp
      (HomComplex.Cochain.ofHom (MonObj.mul (X := A) ▷ A))
      (add_zero ((m + n) + p))).comp
      (HomComplex.Cochain.ofHom (MonObj.mul (X := A)))
      (add_zero ((m + n) + p))).v r s hrs =
    (((((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
      (HomComplex.Cochain.ofHom (C ◁ ComonObj.comul (X := C))) (zero_add 0)).comp
      (HomComplex.Cochain.tensor f (HomComplex.Cochain.tensor g h))
      (zero_add (m + (n + p)))).comp
      (HomComplex.Cochain.ofHom (A ◁ MonObj.mul (X := A)))
      (add_zero (m + (n + p)))).comp
      (HomComplex.Cochain.ofHom (MonObj.mul (X := A)))
      (add_zero (m + (n + p)))).v r s (conv_assoc_v_degree hrs) := by
  have hC : (HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
      (HomComplex.Cochain.ofHom (C ◁ ComonObj.comul (X := C))) (zero_add 0) =
    (HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
      ((HomComplex.Cochain.ofHom (ComonObj.comul (X := C) ▷ C)).comp
        (HomComplex.Cochain.ofHom (α_ C C C).hom) (zero_add 0))
      (zero_add 0) := ofHom_comul_slide
  have hC_v := HomComplex.Cochain.congr_v hC r r (add_zero r)
  have hA : (HomComplex.Cochain.ofHom (MonObj.mul (X := A) ▷ A)).comp
      (HomComplex.Cochain.ofHom (MonObj.mul (X := A))) (zero_add 0) =
    (HomComplex.Cochain.ofHom (α_ A A A).hom).comp
      ((HomComplex.Cochain.ofHom (A ◁ MonObj.mul (X := A))).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := A))) (zero_add 0))
      (zero_add 0) := ofHom_mul_slide
  have hA_v := HomComplex.Cochain.congr_v hA s s (add_zero s)
  have hM := HomComplex.Cochain.tensor_assoc f g h
  have hM_v := HomComplex.Cochain.congr_v hM r s hrs
  have hαC : (α_ C C C).hom = (HomologicalComplex.associator C C C).hom := rfl
  have hαA : (α_ A A A).hom = (HomologicalComplex.associator A A A).hom := rfl
  simp only [HomComplex.Cochain.comp_zero_cochain_v,
    HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v] at hC_v hA_v hM_v ⊢
  rw [hC_v]
  simp only [Category.assoc] at ⊢
  rw [hA_v]
  rw [hαC, hαA] at ⊢
  conv_lhs =>
    arg 2
    arg 2
    rw [← Category.assoc]
    rw [hM_v]
    rw [HomComplex.Cochain.comp_v _ _ _ r r s (add_zero r) (by omega)]
    simp only [HomComplex.Cochain.ofHom_v]
    rw [Category.assoc]


/-- Let R be a commutative ring, C a dg R-coalgebra and A a dg R-algebra, both integer cochain
complexes. Assume all graded tensor coproducts exist, tensoring preserves zero on both sides,
tensoring commutes with the coproducts used for reassociation, and fourfold summand inclusions
determine maps. For homogeneous f,g,h:C→A of integer degrees m,n,k, (f⋆g)⋆h=f⋆(g⋆h) after
transporting degree (m+n)+k to m+(n+k) by associativity of addition. Here f⋆g=μ_A(f⊗g)Δ_C, with
tensor sign (-1)^{np} on left input degree p for |g|=n. -/
theorem conv_assoc {m n p : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n)
    (h : HomComplex.Cochain C A p) :
    cast (congrArg (HomComplex.Cochain C A) (add_assoc m n p))
        (conv (conv f g) h) =
      conv f (conv g h) := by
  apply HomComplex.Cochain.ext
  intro r s hrs
  rw [cochain_cast_v (add_assoc m n p)]
  have eL : conv (conv f g) h =
      (((((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.ofHom (HomologicalComplex.tensorHom
          (ComonObj.comul (X := C)) (𝟙 C))) (zero_add 0)).comp
        (HomComplex.Cochain.tensor (HomComplex.Cochain.tensor f g) h)
        (zero_add ((m + n) + p))).comp
        (HomComplex.Cochain.ofHom (HomologicalComplex.tensorHom
          (MonObj.mul (X := A)) (𝟙 A)))
        (add_zero ((m + n) + p))).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := A)))
        (add_zero ((m + n) + p))) := by
    rw [conv_eq (conv f g) h, tensor_conv_factor_left f g h]
    rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain _ _ _
      (show (m + n) + p + 0 = (m + n) + p from add_zero _)]
    rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain _ _ _
      (show 0 + ((m + n) + p) = (m + n) + p from zero_add _)]
  have eR : conv f (conv g h) =
      (((((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
        (HomComplex.Cochain.ofHom (HomologicalComplex.tensorHom
          (𝟙 C) (ComonObj.comul (X := C)))) (zero_add 0)).comp
        (HomComplex.Cochain.tensor f (HomComplex.Cochain.tensor g h))
        (zero_add (m + (n + p)))).comp
        (HomComplex.Cochain.ofHom (HomologicalComplex.tensorHom
          (𝟙 A) (MonObj.mul (X := A))))
        (add_zero (m + (n + p)))).comp
        (HomComplex.Cochain.ofHom (MonObj.mul (X := A)))
        (add_zero (m + (n + p)))) := by
    rw [conv_eq f (conv g h), tensor_conv_factor_right f g h]
    rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain _ _ _
      (show m + (n + p) + 0 = m + (n + p) from add_zero _)]
    rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain _ _ _
      (show 0 + (m + (n + p)) = m + (n + p) from zero_add _)]
  rw [eL, eR]
  exact conv_assoc_hmid_middle_v f g h (by omega : r + ((m + n) + p) = s)

end CochainComplex
