/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExtTest.Algebra.Category.ModuleCat.ZModFourResidueAdjunctionData
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Tactic.Ring

/-!
**The native residue tensor--Hom adjunction has two genuinely nonexact functors.**

Let $R=\mathbb Z/4$ and $N=\mathbb Z/2$ with its original quotient action.
Use the existing native adjunction $N\otimes_R-\dashv\operatorname{Hom}_R(N,-)$.
The original monomorphism $\nu:N\to R$, $\nu(1)=2$, becomes zero after
tensoring with $N$, while $1\otimes1\in N\otimes_RN$ is nonzero.

The original epimorphism $\pi:R\to N$ becomes zero under
$\operatorname{Hom}_R(N,-)$, although its target contains the nonzero identity
of $N$. Both failures use the actual finite carrier maps and native tensor--Hom
factory. No expected tensor or Hom isomorphism is a premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace ModuleCat.ZModFourResidueAdjunction

/-- **The native left tensor functor for the residue object.**

Let $T(X)=N\otimes_R X$ on the original category of $R$-modules.

Source: derived here.
-/
abbrev tensorFunctor : ModuleCat.{0} R ⥤ ModuleCat.{0} R := MonoidalCategory.tensorLeft N

/-- **The native internal Hom functor for the residue object.**

Let $H(X)=\operatorname{Hom}_R(N,X)$ with the original $R$-module structure.

Source: derived here.
-/
abbrev homFunctor : ModuleCat.{0} R ⥤ ModuleCat.{0} R := MonoidalClosed.ihom N

/-- **The native residue tensor--Hom adjunction.**

The adjunction $T\dashv H$ is the existing closed-module adjunction for $N$.

Source: derived here.
-/
abbrev tensorHomAdjunction : tensorFunctor ⊣ homFunctor := MonoidalClosed.ihom.adjunction N

/-- **Additivity of the original left tensor functor.**

The native tensor functor is additive on morphisms, without being assumed exact.

Source: derived here.
-/
instance tensorFunctor_additive : tensorFunctor.Additive := by infer_instance

/-- **Additivity of the original internal Hom functor.**

The internal Hom functor is additive, as derived from the native adjunction
and additivity of its left tensor functor.

Source: derived here.
-/
instance homFunctor_additive : homFunctor.Additive := tensorHomAdjunction.right_adjoint_additive

/-- **The original residue module is annihilated by two.**

For every $x\in N$, the scalar $2\in R$ acts as zero under the quotient action.

Source: derived here.
-/
theorem twice_residue_zero (x : N) : (2 : R) • x = 0 := by
  fin_cases x <;> decide

/-- **Actual balanced multiplication of two residue coefficients.**

The product $(x,y)\mapsto xy$ on $S=\mathbb Z/2$ is bilinear over $R$
through the original quotient action. This is the data for its native tensor lift.

Source: derived here.
-/
def residueProduct : S →ₗ[R] S →ₗ[R] S :=
  { toFun := fun x =>
      { toFun := fun y => x * y
        map_add' := fun y z => mul_add x y z
        map_smul' := fun r y => by
          change x * (quotient r * y) = quotient r * (x * y)
          ring }
    map_add' := fun x z => by
      apply LinearMap.ext
      intro y
      exact add_mul x z y
    map_smul' := fun r x => by
      apply LinearMap.ext
      intro y
      change (quotient r * x) * y = quotient r * (x * y)
      ring }

/-- **Native tensor lift of the actual balanced residue product.**

The map $N\otimes_RN\to N$ is the native lift of the original bilinear product.

Source: derived here.
-/
def residueTensorProduct : tensorFunctor.obj N ⟶ N :=
  ModuleCat.ofHom (TensorProduct.lift residueProduct)

/-- **The balanced product reads the original tensor unit.**

The actual tensor $1\otimes1$ maps to $1\in N$ under the balanced product.

Source: derived here.
-/
theorem residueTensorProduct_one :
    residueTensorProduct.hom ((1 : N) ⊗ₜ[R] (1 : N)) = (1 : N) := rfl

/-- **The original residue tensor unit is nonzero.**

The tensor $1\otimes1\in N\otimes_RN$ is nonzero, because its actual
balanced-product image is $1\ne0$.

Source: derived here.
-/
theorem residue_tensor_one_ne_zero : ((1 : N) ⊗ₜ[R] (1 : N)) ≠ 0 := by
  intro h
  have he := congrArg residueTensorProduct.hom h
  rw [residueTensorProduct_one, map_zero] at he
  exact one_ne_zero he

/-- **The original inclusion becomes zero under the tensor functor.**

For $m,n\in N$, the image of $m\otimes n$ under $T(\nu)$ is
$m\otimes2\widetilde n=(2m)\otimes\widetilde n=0$. The native tensor
extensionality theorem then gives the actual zero morphism.

Source: derived here.
-/
theorem tensorFunctor_inclusion_zero : tensorFunctor.map inclusion = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m n
  change (N ◁ inclusion) (m ⊗ₜ[R] n) = 0
  rw [ModuleCat.whiskerLeft_apply, inclusion_apply]
  change m ⊗ₜ[R] ((2 : R) • (n.val : R)) = 0
  rw [TensorProduct.tmul_smul, twice_residue_zero, TensorProduct.zero_tmul]

/-- **The tensor functor does not preserve this original monomorphism.**

The actual map $T(\nu)$ is zero and its source contains the nonzero
$1\otimes1$. Hence it is not monic, although the original $\nu$ is monic.

Source: derived here.
-/
theorem tensorFunctor_inclusion_not_mono : ¬ Mono (tensorFunctor.map inclusion) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).1 h
  have he : (tensorFunctor.map inclusion) ((1 : N) ⊗ₜ[R] (1 : N)) =
      (tensorFunctor.map inclusion) 0 := by rw [tensorFunctor_inclusion_zero]; rfl
  exact residue_tensor_one_ne_zero (hi he)

/-- **Every residue-to-ground coefficient is killed by the quotient.**

For an actual $R$-linear $f:N\to A$, its unit value is annihilated by two,
so it is $0$ or $2$ in $R$. Both are killed by $\pi$, and $N$ is generated by its unit.

Source: derived here.
-/
theorem coefficient_projection_zero (f : N ⟶ A) : f ≫ projection = 0 := by
  have htwo : (2 : R) * f.hom (1 : N) = 0 := by
    change (2 : R) • f.hom (1 : N) = 0
    rw [← f.hom.map_smul, twice_residue_zero, map_zero]
  have hunit : projection.hom (f.hom (1 : N)) = 0 := by
    rw [projection_apply]
    generalize hv : f.hom (1 : N) = z at htwo ⊢
    fin_cases z
    · rfl
    · norm_num at htwo
    · rfl
    · norm_num at htwo
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x
  · change projection.hom (f.hom 0) = 0
    rw [map_zero, map_zero]
  · exact hunit

/-- **The original quotient becomes zero under the Hom functor.**

The map $H(\pi)$ sends the actual coefficient $f:N\to A$ to
$\pi\circ f=0$. This is the original native postcomposition map.

Source: derived here.
-/
theorem homFunctor_projection_zero : homFunctor.map projection = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change f ≫ projection = 0
  exact coefficient_projection_zero f

/-- **The Hom functor does not preserve this original epimorphism.**

The actual zero map $H(\pi)$ cannot reach the nonzero identity in
$H(N)=\operatorname{Hom}_R(N,N)$. It is not epic, although $\pi$ is epic.

Source: derived here.
-/
theorem homFunctor_projection_not_epi : ¬ Epi (homFunctor.map projection) := by
  intro h
  obtain ⟨f, hf⟩ := (ModuleCat.epi_iff_surjective _).1 h (𝟙 N : N ⟶ N)
  rw [homFunctor_projection_zero] at hf
  change (0 : N ⟶ N) = 𝟙 N at hf
  have he := congrArg (fun k : N ⟶ N => k.hom (1 : N)) hf
  change (0 : N) = 1 at he
  exact zero_ne_one he

end ModuleCat.ZModFourResidueAdjunction
