/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.ProductRelationCoefficientKernels
public import MathlibExtTest.LinearAlgebra.Quotient.IntegralTwoRelationQuotientControls

/-!
# Original integral product coefficient kernels retain genuine nonzero classes

The original integral relation diag(8,4) is used in both components.
The actual product End pair has upper action in the first component and
lower action in the second. The original first-generator class in the
first component is nonzero and is killed by the actual upper action.

The native quotient product chart supplies the actual product class and
its coefficient-kernel comparison. No kernel outcome or product chart is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open MathlibExt.FiniteRelationCoefficient MathlibExt.ProductRelationCoefficient

namespace MathlibExtTest.ProductIntegralRelationKernelControls

open IntegralTwoRelationEndPairs IntegralTwoRelationQuotientControls

/-- **The original product coefficient quotient keeps both actual relation images.**

**Local data.** Work over R=ℤ with V=(Fin 2→ℤ), g_0,g_1 the coordinate generators,
A=diag(8,4).toLin′, C=V/range A, x=upperPair and y=lowerPair from the original integral relation.
Put E=productRelationPair x y, C_2=(V×V)/range(A.prodMap A), q_0=[(g_0,0)] and
k_0=(q_0,q_0_in_kernel). The actual chart is c=productQuotientChart A A.

The module is \(C_2=(V\times V)/\operatorname{range}(A\times A)\), with original
\(A=\operatorname{diag}(8,4)\).

Source: derived here.
-/
abbrev C₂ := (V × V) ⧸ LinearMap.range (A.prodMap A)

/-- **The original product End pair has upper and lower component actions.**

**Local data.** Work over R=ℤ with V=(Fin 2→ℤ), g_0,g_1 the coordinate generators,
A=diag(8,4).toLin′, C=V/range A, x=upperPair and y=lowerPair from the original integral relation.
Put E=productRelationPair x y, C_2=(V×V)/range(A.prodMap A), q_0=[(g_0,0)] and
k_0=(q_0,q_0_in_kernel). The actual chart is c=productQuotientChart A A.

The actual pair is \(E=x\times y\), with original upper \(x\) and lower \(y\).

**Context.** Native original product relation-pair assembly retains both actual integral relation
squares, without a prescribed quotient action.

Source: derived here.
-/
def E := productRelationPair upperPair lowerPair

/-- **The original first-generator coefficient class is nonzero.**

**Local data.** Work over R=ℤ with V=(Fin 2→ℤ), g_0,g_1 the coordinate generators,
A=diag(8,4).toLin′, C=V/range A, x=upperPair and y=lowerPair from the original integral relation.
Put E=productRelationPair x y, C_2=(V×V)/range(A.prodMap A), q_0=[(g_0,0)] and
k_0=(q_0,q_0_in_kernel). The actual chart is c=productQuotientChart A A.

One has \([g_0]\ne0\) in \(C=V/\operatorname{range}A\).

**Context.** The published actual original coordinate detector maps this class to the nonzero
residue one in \(\mathbb Z/8\).

Source: derived here.
-/
theorem gen0_class_nonzero : (Submodule.Quotient.mk gen0 : C) ≠ 0 := by
  intro hz
  have h := congrArg quotientDetector hz
  change (1 : ZMod 8) = 0 at h
  exact one_ne_zero h

/-- **The original product first-generator class is explicit.**

**Local data.** Work over R=ℤ with V=(Fin 2→ℤ), g_0,g_1 the coordinate generators,
A=diag(8,4).toLin′, C=V/range A, x=upperPair and y=lowerPair from the original integral relation.
Put E=productRelationPair x y, C_2=(V×V)/range(A.prodMap A), q_0=[(g_0,0)] and
k_0=(q_0,q_0_in_kernel). The actual chart is c=productQuotientChart A A.

The class is \(q_0=[(g_0,0)]\in C_2\).

Source: derived here.
-/
def q₀ : C₂ := Submodule.Quotient.mk (gen0,0)

/-- **The actual original product first-generator class is nonzero.**

**Local data.** Work over R=ℤ with V=(Fin 2→ℤ), g_0,g_1 the coordinate generators,
A=diag(8,4).toLin′, C=V/range A, x=upperPair and y=lowerPair from the original integral relation.
Put E=productRelationPair x y, C_2=(V×V)/range(A.prodMap A), q_0=[(g_0,0)] and
k_0=(q_0,q_0_in_kernel). The actual chart is c=productQuotientChart A A.

One has \(q_0\ne0\) in \(C_2\).

**Context.** Its actual quotient product chart has first component the proved nonzero original class
\([g_0]\).

Source: derived here.
-/
theorem q₀_nonzero : q₀ ≠ 0 := by
  intro hz
  have h := congrArg (fun q : C₂ => (productQuotientChart A A q).1) hz
  have h₀ : (Submodule.Quotient.mk gen0 : C) = 0 := by
    simpa only [q₀,productQuotientChart_mk,map_zero] using h
  exact gen0_class_nonzero h₀

/-- **The original product first-generator class is in the actual coefficient kernel.**

**Local data.** Work over R=ℤ with V=(Fin 2→ℤ), g_0,g_1 the coordinate generators,
A=diag(8,4).toLin′, C=V/range A, x=upperPair and y=lowerPair from the original integral relation.
Put E=productRelationPair x y, C_2=(V×V)/range(A.prodMap A), q_0=[(g_0,0)] and
k_0=(q_0,q_0_in_kernel). The actual chart is c=productQuotientChart A A.

One has \(\bar b_E(q_0)=0\).

**Context.** The actual original upper action kills \(g_0\), while the lower action kills zero.
Native original quotient representatives retain both values.

Source: derived here.
-/
theorem q₀_in_kernel : relationQuotientEnd E q₀ = 0 := by
  change Submodule.Quotient.mk (coefficientEnd upperPair gen0,coefficientEnd lowerPair 0) = 0
  rw [upper_gen0,map_zero]
  rfl

/-- **The actual original product coefficient kernel contains a nonzero class.**

**Local data.** Work over R=ℤ with V=(Fin 2→ℤ), g_0,g_1 the coordinate generators,
A=diag(8,4).toLin′, C=V/range A, x=upperPair and y=lowerPair from the original integral relation.
Put E=productRelationPair x y, C_2=(V×V)/range(A.prodMap A), q_0=[(g_0,0)] and
k_0=(q_0,q_0_in_kernel). The actual chart is c=productQuotientChart A A.

The native kernel element is \(k_0=(q_0,\bar b_E(q_0)=0)\ne0\).

**Context.** Its underlying original quotient class is already proved nonzero, so the actual
intrinsic kernel value cannot equal its zero element.

Source: derived here.
-/
def originalKernelClass : (relationQuotientEnd E).ker := ⟨q₀,q₀_in_kernel⟩

/-- **The original product coefficient kernel class is genuinely nonzero.**

**Local data.** Work over R=ℤ with V=(Fin 2→ℤ), g_0,g_1 the coordinate generators,
A=diag(8,4).toLin′, C=V/range A, x=upperPair and y=lowerPair from the original integral relation.
Put E=productRelationPair x y, C_2=(V×V)/range(A.prodMap A), q_0=[(g_0,0)] and
k_0=(q_0,q_0_in_kernel). The actual chart is c=productQuotientChart A A.

One has \(k_0\ne0\) in \(\ker\bar b_E\).

**Context.** Subtype value reflects the actual original quotient class, whose nonzero value was
proved from the native product chart.

Source: derived here.
-/
theorem originalKernelClass_nonzero : originalKernelClass ≠ 0 := by
  intro h
  exact q₀_nonzero (congrArg Subtype.val h)

/-- **The actual original coefficient kernel chart retains the first component class.**

**Local data.** Work over R=ℤ with V=(Fin 2→ℤ), g_0,g_1 the coordinate generators,
A=diag(8,4).toLin′, C=V/range A, x=upperPair and y=lowerPair from the original integral relation.
Put E=productRelationPair x y, C_2=(V×V)/range(A.prodMap A), q_0=[(g_0,0)] and
k_0=(q_0,q_0_in_kernel). The actual chart is c=productQuotientChart A A.

Its first underlying component at \(k_0\) is \([g_0]\).

**Context.** The kernel comparison is the earned restriction of the actual native quotient product
chart, with original coefficient actions retained.

Source: derived here.
-/
theorem originalKernelClass_first_component :
    ((productCoefficientKernelChart upperPair lowerPair originalKernelClass).1 : C) =
      Submodule.Quotient.mk gen0 := rfl

/-- **The actual original product quotient coefficient End is square-zero.**

**Local data.** Work over R=ℤ with V=(Fin 2→ℤ), g_0,g_1 the coordinate generators,
A=diag(8,4).toLin′, C=V/range A, x=upperPair and y=lowerPair from the original integral relation.
Put E=productRelationPair x y, C_2=(V×V)/range(A.prodMap A), q_0=[(g_0,0)] and
k_0=(q_0,q_0_in_kernel). The actual chart is c=productQuotientChart A A.

One has \(\bar b_E^2=0\).

**Context.** Both original component relation pairs are square-zero. Their native product
relation-pair ring homomorphism and original quotient ring action retain this equation.

Source: derived here.
-/
theorem E_quotient_square_zero : (relationQuotientEnd E) ^ 2 = 0 := by
  have h : E ^ 2 = 0 := by
    rw [← productRelationPair_pow,upperPair_sq_zero,lowerPair_sq_zero]
    exact (productRelationPairRingHom A A).map_zero
  exact relationQuotientEnd_nilpotent E 2 h

end MathlibExtTest.ProductIntegralRelationKernelControls
