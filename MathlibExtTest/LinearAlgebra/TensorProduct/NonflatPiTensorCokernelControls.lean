/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FinitePiTensorCokernelNaturality
public import MathlibExtTest.LinearAlgebra.TensorProduct.FinitePiRelationNonflatKernelControls

/-!
# Actual nonflat finite tensorized operator cokernel classes

The original Fin3 nonflat tensor class remains nonzero in the actual
tensorized upper-operator cokernel. The operator itself is zero on the original
tensor quotient, so its cokernel is that same original module by the native
zero-range quotient equivalence. The finite component chart retains the exact
third-factor class and the native identity presentation map retains it.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.NonflatPiTensorCokernel

open MathlibExt.FiniteRelationCoefficient MathlibExt.PiRelationCoefficient
open MathlibExt.PiRelationRange
open IntegralTwoRelationEndPairs NonflatTwoRelationTensorControls FinitePiRelationNonflat

/-- **Actual tensorized upper-operator cokernel.**
Let \(I=\operatorname{Fin}3\), \(V=\operatorname{Fin}2\to\mathbb Z\),
\(A=\operatorname{diag}(8,4)\), \(M=\mathbb Z/2\mathbb Z\), and \(Q_3\) be the
original coefficient-range tensor quotient. With the original constant upperPair
family, define \(D_3=Q_3/\operatorname{range}T_3\), where \(T_3\) is its actual action.

Source: derived here.
-/
abbrev D₃ := Q₃ ⧸ LinearMap.range
  (tensorRelationEnd M (piRelationPair (fun _ : Fin 3 => A) (fun _ => upperPair)))

/-- **Original nonzero third-factor class in the actual operator cokernel.**
For the original \(w_2=[1_M\otimes\operatorname{Pi.single}(2,g_1)]\ne0\),
define \(q_3=[w_2]\in D_3\), with the outer quotient by the actual tensorized operator range.

Source: derived here.
-/
def q₃ : D₃ := Submodule.Quotient.mk w₂

/-- **The actual nonflat tensorized operator range is zero.**
The original constant upperPair tensor action on \(Q_3\) is zero, so its native
range submodule is \(\bot\). This is an earned property of the actual operator.

Source: derived here.
-/
theorem actual_tensorized_range_zero :
    LinearMap.range (tensorRelationEnd M
      (piRelationPair (fun _ : Fin 3 => A) (fun _ => upperPair))) = ⊥ := by
  rw [finite_upper_tensor_action_zero, LinearMap.range_zero]

/-- **Actual tensorized cokernel retains the original module through its zero range.**
For the original \(D_3,Q_3\), native quotEquivOfEqBot and the earned actual
range-zero equality give \(D_3\simeq_{\mathbb Z}Q_3\), retaining original classes.

Source: derived here.
-/
def actualTensorizedCokernelIso : D₃ ≃ₗ[ℤ] Q₃ :=
  Submodule.quotEquivOfEqBot _ actual_tensorized_range_zero

/-- **The actual zero-range cokernel isomorphism keeps the original nonzero class.**
For \(q_3=[w_2]\), the native quotient isomorphism sends it to the same \(w_2\in Q_3\).

Source: derived here.
-/
@[simp]
theorem actualTensorizedCokernelIso_q₃ : actualTensorizedCokernelIso q₃ = w₂ := by
  exact Submodule.quotEquivOfEqBot_apply_mk _ _ w₂

/-- **Original third-factor class is nonzero in the actual tensorized cokernel.**
The actual \(q_3\ne0\), because its earned native zero-range cokernel image
is the original detected \(w_2\ne0\). No tensor preservation of an original kernel is asserted.

Source: derived here.
-/
theorem q₃_nonzero : q₃ ≠ 0 := by
  intro h
  have hw := congrArg actualTensorizedCokernelIso h
  rw [actualTensorizedCokernelIso_q₃, map_zero] at hw
  exact w₂_nonzero hw

/-- **The actual finite cokernel chart retains the original third component.**
Let \(T=\operatorname{tensorRelationEnd}(M,\operatorname{upperPair})\),
\(Q=(M\otimes_{\mathbb Z}V)/J\), and \(c_{M,3}\) be the earned finite operator-cokernel chart.
Its third component at \(q_3\) is \([[1_M\otimes g_1]]\in Q/\operatorname{range}T\).

Source: derived here.
-/
theorem q₃_third_component :
    finitePiTensorCoefficientCokernelChart (M := M) (fun _ : Fin 3 => A)
      (fun _ => upperPair) q₃ 2 =
      (Submodule.Quotient.mk
        (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) :
        Q ⧸ LinearMap.range (tensorRelationEnd M upperPair)) := by
  have hn : n₂ (2 : Fin 3) = gen1 := Pi.single_eq_same _ _
  simp only [q₃, finitePiTensorCoefficientCokernelChart_mk, w₂,
    finitePiTensorQuotientChart_mk_tmul, hn]

/-- **The actual tensor coefficient in the cokernel example remains nonflat.**
The coefficient is the original \(M=\mathbb Z/2\mathbb Z\), whose actual regular-principal
probe already proves \(\neg\operatorname{Flat}_{\mathbb Z}(M)\). This is a retained
input fact about the concrete module, not a flatness premise of any chart.

Source: derived here.
-/
theorem actual_coefficient_nonflat : ¬ Module.Flat ℤ M :=
  FinitePiRelationNonflat.actual_coefficient_nonflat

end MathlibExtTest.NonflatPiTensorCokernel
