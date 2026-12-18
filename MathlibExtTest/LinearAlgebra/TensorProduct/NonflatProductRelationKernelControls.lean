/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.LinearAlgebra.Quotient.ProductIntegralOrderedCoefficientControls
public import MathlibExtTest.LinearAlgebra.TensorProduct.NonflatTwoRelationTensorControls

/-!
# Actual nonflat tensor product relation action has a new nonzero kernel class

The original nonflat Z/2 probe kills the upper component action while
the lower component action remains nonzero. The actual native product tensor
quotient chart retains both original component tensor classes. Its first
second-generator class is nonzero and killed by the actual product action.

The original coefficient class with the same second-generator value is
not in the original coefficient kernel. Thus the actual nonflat tensor
kernel is genuinely new, without assuming tensor preserves an earlier kernel.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open MathlibExt.FiniteRelationCoefficient MathlibExt.ProductRelationCoefficient

namespace MathlibExtTest.NonflatProductRelationKernelControls

open IntegralTwoRelationEndPairs IntegralTwoRelationQuotientControls
open ProductIntegralRelationKernelControls NonflatTwoRelationTensorControls

/-- **The actual original product tensor coefficient quotient is explicit.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators,
M=ZMod 2 and E=productRelationPair upperPair lowerPair. Put C_2=(V×V)/range(A.prodMap A),
J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J, w=[1⊗(g_1,0)] and
T_E=tensorRelationEnd M E. The actual chart is c_M=productTensorQuotientChart M A A.

The module is \(Q_2=(M\otimes(V\times V))/J_{M,\operatorname{range}(A\times A)}\), with original
\(M=\mathbb Z/2\).

Source: derived here.
-/
abbrev Q₂ := (M ⊗[ℤ] (V × V)) ⧸
  MathlibExt.TensorCoefficientQuotient.coefficientRange M (LinearMap.range (A.prodMap A))

/-- **The original product tensor kernel candidate is explicit.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators,
M=ZMod 2 and E=productRelationPair upperPair lowerPair. Put C_2=(V×V)/range(A.prodMap A),
J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J, w=[1⊗(g_1,0)] and
T_E=tensorRelationEnd M E. The actual chart is c_M=productTensorQuotientChart M A A.

The class is \(w=[1\otimes(g_1,0)]\in Q_2\).

Source: derived here.
-/
def w : Q₂ := Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] (gen1,0))

/-- **The original tensor product kernel candidate is genuinely nonzero.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators,
M=ZMod 2 and E=productRelationPair upperPair lowerPair. Put C_2=(V×V)/range(A.prodMap A),
J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J, w=[1⊗(g_1,0)] and
T_E=tensorRelationEnd M E. The actual chart is c_M=productTensorQuotientChart M A A.

One has \(w\ne0\).

**Context.** Its actual product tensor chart has first component the published original nonzero
class \([1\otimes g_1]\), detected in Z/2.

Source: derived here.
-/
theorem w_nonzero : w ≠ 0 := by
  intro hz
  have h := congrArg (fun q : Q₂ => (productTensorQuotientChart M A A q).1) hz
  have h₀ : (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) = 0 := by
    simpa only [w,productTensorQuotientChart_mk_tmul,map_zero] using h
  exact tensor_gen1_class_nonzero h₀

/-- **The actual original product tensor action kills the nonzero candidate.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators,
M=ZMod 2 and E=productRelationPair upperPair lowerPair. Put C_2=(V×V)/range(A.prodMap A),
J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J, w=[1⊗(g_1,0)] and
T_E=tensorRelationEnd M E. The actual chart is c_M=productTensorQuotientChart M A A.

One has \(T_E(w)=0\).

**Context.** Native actual product tensor chart action has components \((T_x([1\otimes
g_1]),T_y(0))\), both zero by the original nonflat component values.

Source: derived here.
-/
theorem w_tensor_kernel : tensorRelationEnd M E w = 0 := by
  apply (productTensorQuotientChart M A A).injective
  change productTensorQuotientChart M A A
    (tensorRelationEnd M (productRelationPair upperPair lowerPair) w) = _
  rw [map_zero,productTensorQuotientChart_action_value]
  change (tensorRelationEnd M upperPair (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1)),
    tensorRelationEnd M lowerPair 0) = 0
  rw [upper_tensor_relationEnd_zero,LinearMap.zero_apply,map_zero]

/-- **The actual product tensor coefficient kernel has a nonzero original class.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators,
M=ZMod 2 and E=productRelationPair upperPair lowerPair. Put C_2=(V×V)/range(A.prodMap A),
J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J, w=[1⊗(g_1,0)] and
T_E=tensorRelationEnd M E. The actual chart is c_M=productTensorQuotientChart M A A.

The native element \((w,T_E(w)=0)\) is nonzero in \(\ker T_E\).

**Context.** Its underlying original tensor quotient class is proved nonzero, without an expected
kernel object or flat-tensor comparison.

Source: derived here.
-/
def actualTensorKernelClass : (tensorRelationEnd M E).ker := ⟨w,w_tensor_kernel⟩

/-- **The actual tensor product coefficient kernel class is genuinely nonzero.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators,
M=ZMod 2 and E=productRelationPair upperPair lowerPair. Put C_2=(V×V)/range(A.prodMap A),
J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J, w=[1⊗(g_1,0)] and
T_E=tensorRelationEnd M E. The actual chart is c_M=productTensorQuotientChart M A A.

One has \(k_M\ne0\) in \(\ker T_E\).

Source: derived here.
-/
theorem actualTensorKernelClass_nonzero : actualTensorKernelClass ≠ 0 := by
  intro h
  exact w_nonzero (congrArg Subtype.val h)

/-- **The corresponding original coefficient class is not in the original product kernel.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators,
M=ZMod 2 and E=productRelationPair upperPair lowerPair. Put C_2=(V×V)/range(A.prodMap A),
J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J, w=[1⊗(g_1,0)] and
T_E=tensorRelationEnd M E. The actual chart is c_M=productTensorQuotientChart M A A.

One has \(\bar b_E([(g_1,0)])\ne0\) in \(C_2\).

**Context.** The original first component is \([2g_0]\), proved nonzero before tensoring. The actual
native quotient product chart retains that value.

Source: derived here.
-/
theorem original_second_generator_not_in_kernel :
    relationQuotientEnd E (Submodule.Quotient.mk (gen1,0)) ≠ (0 : C₂) := by
  intro hz
  have h := congrArg (fun q : C₂ => (productQuotientChart A A q).1) hz
  simp only [E,productQuotientChart_action_value,productQuotientChart_mk,map_zero] at h
  rw [upper_quotient_gen1] at h
  exact twice_gen0_class_nonzero h

/-- **The actual original product tensor action remains nonzero.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators,
M=ZMod 2 and E=productRelationPair upperPair lowerPair. Put C_2=(V×V)/range(A.prodMap A),
J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J, w=[1⊗(g_1,0)] and
T_E=tensorRelationEnd M E. The actual chart is c_M=productTensorQuotientChart M A A.

One has \(T_E\ne0\), although its original first component action is killed by tensoring.

**Context.** The original tensor class \([1\otimes(0,g_0)]\) has second component image \([1\otimes
g_1]\ne0\) under the actual lower tensor action.

Source: derived here.
-/
theorem product_tensor_action_nonzero : tensorRelationEnd M E ≠ 0 := by
  intro hz
  have h := congrArg (fun q : Q₂ => (productTensorQuotientChart M A A q).2)
    (LinearMap.congr_fun hz (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] (0,gen0))))
  simp only [E,LinearMap.zero_apply,productTensorQuotientChart_action_value,
    productTensorQuotientChart_mk_tmul,map_zero] at h
  rw [lower_tensor_gen0] at h
  exact tensor_gen1_class_nonzero h

/-- **Actual nonflat tensoring creates a genuine new product coefficient kernel value.**

**Local data.** Work over ℤ with V=(Fin 2→ℤ), A=diag(8,4).toLin′, g_0,g_1 the coordinate generators,
M=ZMod 2 and E=productRelationPair upperPair lowerPair. Put C_2=(V×V)/range(A.prodMap A),
J=coefficientRange M (range(A.prodMap A)), Q_2=(M⊗[ℤ](V×V))/J, w=[1⊗(g_1,0)] and
T_E=tensorRelationEnd M E. The actual chart is c_M=productTensorQuotientChart M A A.

The original class \([(g_1,0)]\) has nonzero original action, while \([1\otimes(g_1,0)]\ne0\) has
zero actual tensor action.

**Context.** Both original and tensor values are independently proved using their actual native
charts; no tensor kernel-preservation premise is assumed.

Source: derived here.
-/
theorem actual_nonflat_product_kernel_growth :
    relationQuotientEnd E (Submodule.Quotient.mk (gen1,0)) ≠ (0 : C₂) ∧
      w ≠ 0 ∧ tensorRelationEnd M E w = 0 :=
  ⟨original_second_generator_not_in_kernel,w_nonzero,w_tensor_kernel⟩

end MathlibExtTest.NonflatProductRelationKernelControls
