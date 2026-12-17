/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientYonedaMiddleBalance
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialKernel
public import MathlibExtTest.Algebra.Homology.TensorSixCoefficientExtObjectTests

/-!
# Polynomial and ordered matrix actions on nonexact tensor-six Ext classes

Let $k=\mathbb Z/6\mathbb Z$ and $F(M)$ be the underlying abelian group of
$k\otimes_{\mathbb Z}M$. Use the original coefficient map from natural
endomorphisms of the identity on integer modules. The existing tensor unitor
and cyclic Ext chart give a nonzero class $\alpha\in\operatorname{Ext}^1(F(\mathbb Z),k)$.
Its two inclusions into the target $k\oplus k$ distinguish $E_{12}E_{21}$ from
$E_{21}E_{12}$, realize polynomial annihilation, and give actual nonzero
positive-degree Yoneda pairings. The nonexact tensor functor induces no map on Ext.

Source: derived here.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open MathlibExtTest.TensorSixCoefficientExtObject

namespace MathlibExtTest.TensorSixPolynomialYonedaMatrix

attribute [local instance] MathlibExtTest.TensorSixCoefficientExtObject.nativeHasExt

/-- **The original degree-one coefficient module functor.** For
$F(M)=\operatorname{underlying}(k\otimes_{\mathbb Z}M)$ with $k=\mathbb Z/6\mathbb Z$,
use the original natural source-coefficient action on
$\operatorname{Ext}^1(F(\mathbb Z),Y)$.

Source: derived here.
-/
abbrev coefficientModule : D ⥤ ModuleCat.{1} (End I)ᵐᵒᵖ :=
  F.coefficientExtTargetFunctor coefficients regular 1

local instance : coefficientModule.Additive :=
  F.coefficientExtTargetFunctor_additive coefficients regular 1

/-- **The original binary residue target.** For $k=\mathbb Z/6\mathbb Z$, use the
actual categorical biproduct $V=k\oplus k$ as the target of the tensor-six Ext
classes, retaining its original inclusions and projections.

Source: derived here.
-/
abbrev matrixTarget : D := target ⊞ target

/-- **The first genuine positive Ext basis class.** For the tensor-six functor
$F$ and the original nonzero cyclic class $\alpha\in\operatorname{Ext}^1(F(\mathbb Z),k)$,
let $e_1$ be its image along the original first inclusion $k\to k\oplus k$.

Source: derived here.
-/
def basisOne : coefficientModule.obj matrixTarget :=
  coefficientModule.map biprod.inl
    (show coefficientModule.obj target from mappedPositive)

/-- **The second genuine positive Ext basis class.** For the tensor-six functor
$F$ and the original nonzero cyclic class $\alpha\in\operatorname{Ext}^1(F(\mathbb Z),k)$,
let $e_2$ be its image along the original second inclusion $k\to k\oplus k$.

Source: derived here.
-/
def basisTwo : coefficientModule.obj matrixTarget :=
  coefficientModule.map biprod.inr
    (show coefficientModule.obj target from mappedPositive)

/-- **The first original projection reads the first class.** For the tensor-six
functor, $k=\mathbb Z/6\mathbb Z$ and the positive class $e_1$ in target $k\oplus k$,
postcomposition by the first projection returns the original class $\alpha$.

Source: derived here.
-/
theorem basisOne_fst : coefficientModule.map biprod.fst basisOne =
    (show coefficientModule.obj target from mappedPositive) := by
  change (coefficientModule.map biprod.inl ≫ coefficientModule.map biprod.fst)
    (show coefficientModule.obj target from mappedPositive) = _
  rw [← Functor.map_comp, biprod.inl_fst, Functor.map_id]

/-- **The second original projection kills the first class.** For the tensor-six
functor and its positive class $e_1$ in target $k\oplus k$, postcomposition by the
original second projection is zero.

Source: derived here.
-/
theorem basisOne_snd : coefficientModule.map biprod.snd basisOne = 0 := by
  change (coefficientModule.map biprod.inl ≫ coefficientModule.map biprod.snd)
    (show coefficientModule.obj target from mappedPositive) = 0
  rw [← Functor.map_comp, biprod.inl_snd, Functor.map_zero]

/-- **The first original projection kills the second class.** For the tensor-six
functor and its positive class $e_2$ in target $k\oplus k$, postcomposition by the
original first projection is zero.

Source: derived here.
-/
theorem basisTwo_fst : coefficientModule.map biprod.fst basisTwo = 0 := by
  change (coefficientModule.map biprod.inr ≫ coefficientModule.map biprod.fst)
    (show coefficientModule.obj target from mappedPositive) = 0
  rw [← Functor.map_comp, biprod.inr_fst, Functor.map_zero]

/-- **The second original projection reads the second class.** For the tensor-six
functor and its positive class $e_2$ in target $k\oplus k$, postcomposition by the
original second projection returns the original nonzero cyclic class $\alpha$.

Source: derived here.
-/
theorem basisTwo_snd : coefficientModule.map biprod.snd basisTwo =
    (show coefficientModule.obj target from mappedPositive) := by
  change (coefficientModule.map biprod.inr ≫ coefficientModule.map biprod.snd)
    (show coefficientModule.obj target from mappedPositive) = _
  rw [← Functor.map_comp, biprod.inr_snd, Functor.map_id]

/-- **The first positive class is nonzero.** For the tensor-six functor and
$k=\mathbb Z/6\mathbb Z$, the class $e_1$ in $\operatorname{Ext}^1(F(\mathbb Z),k\oplus k)$
is nonzero because its original first projection is the genuine nonzero cyclic
class $\alpha$.

Source: derived here.
-/
theorem basisOne_ne_zero : basisOne ≠ 0 := by
  intro h
  have hp := congrArg (fun ξ => coefficientModule.map biprod.fst ξ) h
  rw [basisOne_fst, show coefficientModule.map biprod.fst 0 = 0 from
    (coefficientModule.map biprod.fst).hom.map_zero] at hp
  exact mappedPositive_ne_zero hp

/-- **The second positive class is nonzero.** For the tensor-six functor and
$k=\mathbb Z/6\mathbb Z$, the class $e_2$ is nonzero because its original second
projection is the genuine nonzero cyclic Ext class $\alpha$.

Source: derived here.
-/
theorem basisTwo_ne_zero : basisTwo ≠ 0 := by
  intro h
  have hp := congrArg (fun ξ => coefficientModule.map biprod.snd ξ) h
  rw [basisTwo_snd, show coefficientModule.map biprod.snd 0 = 0 from
    (coefficientModule.map biprod.snd).hom.map_zero] at hp
  exact mappedPositive_ne_zero hp

/-- **The original upper off-diagonal endomorphism.** For the actual target
$V=k\oplus k$, with $k=\mathbb Z/6\mathbb Z$, the endomorphism $E_{12}$ is the original
second projection followed by the first inclusion.

Source: derived here.
-/
def upper : End matrixTarget := End.of (biprod.snd ≫ biprod.inl)

/-- **The original lower off-diagonal endomorphism.** For the actual target
$V=k\oplus k$, with $k=\mathbb Z/6\mathbb Z$, the endomorphism $E_{21}$ is the original
first projection followed by the second inclusion.

Source: derived here.
-/
def lower : End matrixTarget := End.of (biprod.fst ≫ biprod.inr)

/-- **The original target-ring action.** For the tensor-six functor and its
original coefficient map, use the existing target-ring representation on
$\operatorname{Ext}^1(F(\mathbb Z),k\oplus k)$ for every endomorphism of $k\oplus k$.

Source: derived here.
-/
abbrev action : End matrixTarget →+* End (coefficientModule.obj matrixTarget) :=
  F.coefficientExtTargetEndRingHom coefficients regular matrixTarget 1

/-- **The upper matrix kills the first positive class.** For the tensor-six
classes in $k\oplus k$, the original action satisfies $E_{12}e_1=0$.

Source: derived here.
-/
theorem upper_basisOne : (action upper).asHom basisOne = 0 := by
  change (coefficientModule.map biprod.inl ≫
    coefficientModule.map (biprod.snd ≫ biprod.inl))
      (show coefficientModule.obj target from mappedPositive) = 0
  rw [← Functor.map_comp]
  simp only [Category.assoc, biprod.inl_snd_assoc, zero_comp, Functor.map_zero]

/-- **The upper matrix reads the second positive class.** For the tensor-six
classes in $k\oplus k$, the original action satisfies $E_{12}e_2=e_1$.

Source: derived here.
-/
theorem upper_basisTwo : (action upper).asHom basisTwo = basisOne := by
  change (coefficientModule.map biprod.inr ≫
    coefficientModule.map (biprod.snd ≫ biprod.inl))
      (show coefficientModule.obj target from mappedPositive) = _
  rw [← Functor.map_comp]
  simp only [Category.assoc, biprod.inr_snd_assoc, Category.id_comp]

/-- **The lower matrix reads the first positive class.** For the tensor-six
classes in $k\oplus k$, the original action satisfies $E_{21}e_1=e_2$.

Source: derived here.
-/
theorem lower_basisOne : (action lower).asHom basisOne = basisTwo := by
  change (coefficientModule.map biprod.inl ≫
    coefficientModule.map (biprod.fst ≫ biprod.inr))
      (show coefficientModule.obj target from mappedPositive) = _
  rw [← Functor.map_comp]
  simp only [Category.assoc, biprod.inl_fst_assoc, Category.id_comp]

/-- **The lower matrix kills the second positive class.** For the tensor-six
classes in $k\oplus k$, the original action satisfies $E_{21}e_2=0$.

Source: derived here.
-/
theorem lower_basisTwo : (action lower).asHom basisTwo = 0 := by
  change (coefficientModule.map biprod.inr ≫
    coefficientModule.map (biprod.fst ≫ biprod.inr))
      (show coefficientModule.obj target from mappedPositive) = 0
  rw [← Functor.map_comp]
  simp only [Category.assoc, biprod.inr_fst_assoc, zero_comp, Functor.map_zero]

/-- **The original upper matrix squares to zero.** For the actual target
$k\oplus k$, the two original biproduct arrows give $E_{12}^2=0$ before taking Ext.

Source: derived here.
-/
theorem upper_sq : upper ^ 2 = 0 := by
  rw [pow_two]
  apply End.ext
  change (biprod.snd ≫ biprod.inl) ≫ (biprod.snd ≫ biprod.inl) = 0
  simp only [Category.assoc, biprod.inl_snd_assoc, zero_comp, comp_zero]

/-- **The original lower matrix squares to zero.** For the actual target
$k\oplus k$, the two original biproduct arrows give $E_{21}^2=0$ before taking Ext.

Source: derived here.
-/
theorem lower_sq : lower ^ 2 = 0 := by
  rw [pow_two]
  apply End.ext
  change (biprod.fst ≫ biprod.inr) ≫ (biprod.fst ≫ biprod.inr) = 0
  simp only [Category.assoc, biprod.inr_fst_assoc, zero_comp, comp_zero]

/-- **The first ordered matrix product fixes the first positive class.** For the
tensor-six Ext action, $E_{12}E_{21}e_1=e_1$. Endomorphism multiplication applies
$E_{21}$ first and then $E_{12}$.

Source: derived here.
-/
theorem upper_lower_basisOne : (action (upper * lower)).asHom basisOne = basisOne := by
  rw [map_mul]
  change (action upper).asHom ((action lower).asHom basisOne) = basisOne
  rw [lower_basisOne, upper_basisTwo]

/-- **The opposite ordered product kills the first positive class.** For the
tensor-six Ext action, $E_{21}E_{12}e_1=0$, with the original categorical order.

Source: derived here.
-/
theorem lower_upper_basisOne : (action (lower * upper)).asHom basisOne = 0 := by
  rw [map_mul]
  change (action lower).asHom ((action upper).asHom basisOne) = 0
  rw [upper_basisOne]
  exact (action lower).asHom.hom.map_zero

/-- **The noncommutative order is detected by positive Ext.** For the actual
endomorphisms of $k\oplus k$ acting on the tensor-six degree-one classes,
$E_{12}E_{21}\ne E_{21}E_{12}$ because their actions on $e_1$ are $e_1\ne0$ and $0$.

Source: derived here.
-/
theorem upper_lower_ne_lower_upper : upper * lower ≠ lower * upper := by
  intro h
  have he := congrArg (fun b : End matrixTarget => (action b).asHom basisOne) h
  rw [upper_lower_basisOne, lower_upper_basisOne] at he
  exact basisOne_ne_zero he

/-- **The squared variable annihilates the whole positive Ext module.** For the
tensor-six target and its upper matrix, the actual polynomial operator of $T^2$
is zero in degree one because the original matrix satisfies $E_{12}^2=0$.

Source: derived here.
-/
theorem squared_variable_operator :
    F.coefficientExtPolynomialRingHom coefficients regular matrixTarget 1 upper
      (Polynomial.X ^ 2) = 0 := by
  rw [Functor.coefficientExtPolynomialRingHom_X_pow, ← map_pow, upper_sq, map_zero]

/-- **The complementary polynomial acts by identity.** For the tensor-six target
and its upper matrix, the actual degree-one operator of $1-T^2$ is identity.

Source: derived here.
-/
theorem one_sub_squared_operator :
    F.coefficientExtPolynomialRingHom coefficients regular matrixTarget 1 upper
      (1 - Polynomial.X ^ 2) = 1 := by
  rw [map_sub, map_one, squared_variable_operator, sub_zero]

/-- **The first positive class is annihilated by the variable.** For the tensor-six
target, the original class $e_1$ lies in the kernel of $T(E_{12})$.

Source: derived here.
-/
theorem basisOne_mem_variable_kernel :
    basisOne ∈ F.coefficientExtPolynomialKernel coefficients regular matrixTarget 1
      upper Polynomial.X := by
  change (F.coefficientExtPolynomialRingHom coefficients regular matrixTarget 1
    upper Polynomial.X).asHom basisOne = 0
  rw [Functor.coefficientExtPolynomialRingHom_X]
  exact upper_basisOne

/-- **The second positive class survives the variable.** For the tensor-six
target, $e_2$ does not lie in the kernel of $T(E_{12})$, since its original image
is the nonzero class $e_1$.

Source: derived here.
-/
theorem basisTwo_not_mem_variable_kernel :
    basisTwo ∉ F.coefficientExtPolynomialKernel coefficients regular matrixTarget 1
      upper Polynomial.X := by
  intro h
  change (F.coefficientExtPolynomialRingHom coefficients regular matrixTarget 1
    upper Polynomial.X).asHom basisTwo = 0 at h
  rw [Functor.coefficientExtPolynomialRingHom_X, upper_basisTwo] at h
  exact basisOne_ne_zero h

/-- **A genuine positive-degree two-sided Yoneda value.** For the tensor-six
classes, first act on $e_2$ by $E_{12}$ and then pair with the degree-zero class
of $E_{21}$. The original result is the nonzero positive class $e_2$.

Source: derived here.
-/
theorem paired_upper_lower_basisTwo :
    F.coefficientExtYonedaPairing coefficients regular (add_zero 1)
      (Ext.mk₀ lower.asHom) ((action upper).asHom basisTwo) = basisTwo := by
  rw [upper_basisTwo]
  change (action lower).asHom basisOne = basisTwo
  exact lower_basisOne

/-- **The opposite two-sided Yoneda value is zero.** For the tensor-six classes,
first act on $e_2$ by $E_{21}$ and then pair with the degree-zero class of $E_{12}$.
The original positive-degree result is zero.

Source: derived here.
-/
theorem paired_lower_upper_basisTwo :
    F.coefficientExtYonedaPairing coefficients regular (add_zero 1)
      (Ext.mk₀ upper.asHom) ((action lower).asHom basisTwo) = 0 := by
  rw [lower_basisTwo]
  exact (F.coefficientExtYonedaPairing coefficients regular (add_zero 1)
    (Ext.mk₀ upper.asHom)).map_zero

/-- **The nonzero first polynomial-kernel element.** For the tensor-six target,
retain the original class $e_1\ne0$ with its proved annihilation by $T(E_{12})$.

Source: derived here.
-/
def kernelBasisOne :
    F.coefficientExtPolynomialKernel coefficients regular matrixTarget 1
      upper Polynomial.X := ⟨basisOne, basisOne_mem_variable_kernel⟩

/-- **The original second projection is an intertwiner.** For the actual target
$k\oplus k$, the original second projection intertwines $E_{12}$ with the zero
endomorphism of $k$.

Source: derived here.
-/
theorem upper_snd : upper.asHom ≫ biprod.snd =
    biprod.snd ≫ (0 : End target).asHom := by
  change (biprod.snd ≫ biprod.inl) ≫ biprod.snd = biprod.snd ≫ (0 : target ⟶ target)
  simp only [Category.assoc, biprod.inl_snd, comp_zero]

/-- **The computed kernel map kills a nonzero actual class.** For the tensor-six
positive Ext module, restrict the original second projection to the kernel of
$T(E_{12})$. It sends the original nonzero class $e_1$ to zero in the kernel of
$T(0)$.

Source: derived here.
-/
theorem kernel_projection_kills_basisOne :
    F.coefficientExtPolynomialKernelTargetMap coefficients regular 1 upper 0 biprod.snd
      upper_snd Polynomial.X kernelBasisOne = 0 := by
  apply Subtype.ext
  change coefficientModule.map biprod.snd basisOne = 0
  exact basisOne_snd

/-- **The actual kernel projection is noninjective.** For the tensor-six positive
Ext module, the computed second-projection map of polynomial kernels is not
injective: it kills the original nonzero element $e_1$.

Source: derived here.
-/
theorem kernel_projection_not_injective :
    ¬ Function.Injective
      (F.coefficientExtPolynomialKernelTargetMap coefficients regular 1 upper 0
        biprod.snd upper_snd Polynomial.X) := by
  intro hi
  have he :
      F.coefficientExtPolynomialKernelTargetMap coefficients regular 1 upper 0 biprod.snd
          upper_snd Polynomial.X kernelBasisOne =
        F.coefficientExtPolynomialKernelTargetMap coefficients regular 1 upper 0
          biprod.snd upper_snd Polynomial.X 0 := by
    rw [kernel_projection_kills_basisOne, LinearMap.map_zero]
  have hv := congrArg Subtype.val (hi he)
  exact basisOne_ne_zero hv

/-- **A genuine source coefficient is killed on the first matrix class.** For the
tensor-six coefficient action, the original source coefficient $6$ annihilates
the nonzero positive class $e_1$, retaining the nonfaithful scalar action.

Source: derived here.
-/
theorem coefficient_six_basisOne : (MulOpposite.op (scalar 6)) • basisOne = 0 := by
  change (MulOpposite.op (scalar 6)) •
    coefficientModule.map biprod.inl
      (show coefficientModule.obj target from mappedPositive) = 0
  rw [← (coefficientModule.map biprod.inl).hom.map_smul, coefficient_six_mappedPositive]
  exact (coefficientModule.map biprod.inl).hom.map_zero

/-- **The original source-seven coefficient fixes the first matrix class.** For
the tensor-six coefficient action, the original source coefficient $7$ fixes
the nonzero positive class $e_1$ through the same actual scalar map.

Source: derived here.
-/
theorem coefficient_seven_basisOne : (MulOpposite.op (scalar 7)) • basisOne = basisOne := by
  change (MulOpposite.op (scalar 7)) •
    coefficientModule.map biprod.inl
      (show coefficientModule.obj target from mappedPositive) = _
  rw [← (coefficientModule.map biprod.inl).hom.map_smul, coefficient_seven_mappedPositive]

end MathlibExtTest.TensorSixPolynomialYonedaMatrix
