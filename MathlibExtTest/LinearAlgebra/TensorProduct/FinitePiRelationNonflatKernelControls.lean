/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FinitePiRelationTensorKernels
public import MathlibExtTest.LinearAlgebra.TensorProduct.NonflatTwoRelationTensorControls
public import MathlibExtTest.LinearAlgebra.TensorProduct.NonflatIntegralPrincipalRelationControls

/-!
# Actual finite indexed nonflat tensor kernel growth

The actual Fin3 tensor quotient has a detected nonzero third-factor class in the tensorized coefficient kernel, while its original quotient representative lies outside the original kernel. The coefficient module is the original nonflat ZMod2.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.FinitePiRelationNonflat

open MathlibExt.FiniteRelationCoefficient MathlibExt.PiRelationCoefficient
open IntegralTwoRelationEndPairs IntegralTwoRelationQuotientControls
open NonflatTwoRelationTensorControls

/-- **Actual finite three-factor tensor relation quotient.**

Work over ℤ with I=Fin3, V=Fin2→ℤ, A=diag(8,4).toLin′, M=ZMod2 and X_i=upperPair. Put
J_3=coefficientRange M(range(LinearMap.piMap(fun i=>A))) and Q_3=(M⊗_ℤ(I→V))/J_3. Let n_2=Pi.single
2 g_1 and w_2=[1_M⊗n_2]. Its third component is the original nonzero one-factor class [1_M⊗g_1].

Q_3 is the original coefficient-range quotient, with the earned finite tensor/Pi chart
c_{M,3}:Q_3≃_ℤ(I→Q).

Source: derived here.
-/
abbrev Q₃ := ((M ⊗[ℤ] (Fin 3 → V)) ⧸
  MathlibExt.TensorCoefficientQuotient.coefficientRange M
    (LinearMap.range (LinearMap.piMap (fun _ : Fin 3 => A))))

/-- **Original third-factor representative.**

Work over ℤ with I=Fin3, V=Fin2→ℤ, A=diag(8,4).toLin′, M=ZMod2 and X_i=upperPair. Put
J_3=coefficientRange M(range(LinearMap.piMap(fun i=>A))) and Q_3=(M⊗_ℤ(I→V))/J_3. Let n_2=Pi.single
2 g_1 and w_2=[1_M⊗n_2]. Its third component is the original nonzero one-factor class [1_M⊗g_1].

n_2 has value g_1 at factor2 and zero at the other original factors.

Source: derived here.
-/
def n₂ : Fin 3 → V := Pi.single 2 gen1

/-- **Actual pure tensor class supported at the third original factor.**

Work over ℤ with I=Fin3, V=Fin2→ℤ, A=diag(8,4).toLin′, M=ZMod2 and X_i=upperPair. Put
J_3=coefficientRange M(range(LinearMap.piMap(fun i=>A))) and Q_3=(M⊗_ℤ(I→V))/J_3. Let n_2=Pi.single
2 g_1 and w_2=[1_M⊗n_2]. Its third component is the original nonzero one-factor class [1_M⊗g_1].

w_2=[1_M⊗n_2] belongs to the actual quotient Q_3.

Source: derived here.
-/
def w₂ : Q₃ := Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] n₂)

/-- **The original third-factor tensor class is nonzero.**

Work over ℤ with I=Fin3, V=Fin2→ℤ, A=diag(8,4).toLin′, M=ZMod2 and X_i=upperPair. Put
J_3=coefficientRange M(range(LinearMap.piMap(fun i=>A))) and Q_3=(M⊗_ℤ(I→V))/J_3. Let n_2=Pi.single
2 g_1 and w_2=[1_M⊗n_2]. Its third component is the original nonzero one-factor class [1_M⊗g_1].

w_2≠0, detected by c_{M,3}(w_2)_2=[1_M⊗g_1]≠0 in the actual one-factor quotient Q.

Source: derived here.
-/
theorem w₂_nonzero : w₂ ≠ 0 := by
  intro h
  have hc := congrArg (fun q =>
    finitePiTensorQuotientChart M (fun _ : Fin 3 => A) q (2 : Fin 3)) h
  have hv : n₂ (2 : Fin 3) = gen1 := Pi.single_eq_same _ _
  have hz : (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) = 0 := by
    simpa only [w₂, finitePiTensorQuotientChart_mk_tmul, hv, map_zero, Pi.zero_apply] using hc
  exact tensor_gen1_class_nonzero hz

/-- **The actual tensorized three-factor upper action is zero.**

Work over ℤ with I=Fin3, V=Fin2→ℤ, A=diag(8,4).toLin′, M=ZMod2 and X_i=upperPair. Put
J_3=coefficientRange M(range(LinearMap.piMap(fun i=>A))) and Q_3=(M⊗_ℤ(I→V))/J_3. Let n_2=Pi.single
2 g_1 and w_2=[1_M⊗n_2]. Its third component is the original nonzero one-factor class [1_M⊗g_1].

tensorRelationEnd M(Φ(X))=0. This is earned from the actual finite tensor chart and the existing
one-factor zero action, not a flatness premise.

Source: derived here.
-/
theorem finite_upper_tensor_action_zero :
    tensorRelationEnd M (piRelationPair (fun _ : Fin 3 => A) (fun _ => upperPair)) = 0 := by
  apply LinearMap.ext
  intro q
  apply (finitePiTensorQuotientChart M (fun _ : Fin 3 => A)).injective
  have h := LinearMap.congr_fun
    (finitePiTensorQuotientChart_action (M := M) (fun _ : Fin 3 => A) (fun _ => upperPair)) q
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    upper_tensor_relationEnd_zero, LinearMap.piMap, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.zero_apply, map_zero] using h

/-- **Original finite tensor action has a detected nonzero kernel element.**

Work over ℤ with I=Fin3, V=Fin2→ℤ, A=diag(8,4).toLin′, M=ZMod2 and X_i=upperPair. Put
J_3=coefficientRange M(range(LinearMap.piMap(fun i=>A))) and Q_3=(M⊗_ℤ(I→V))/J_3. Let n_2=Pi.single
2 g_1 and w_2=[1_M⊗n_2]. Its third component is the original nonzero one-factor class [1_M⊗g_1].

w_2≠0 and tensorRelationEnd M(Φ(X))(w_2)=0, so w_2 gives an actual nonzero class in the original
tensor-action kernel.

Source: derived here.
-/
theorem actual_finite_tensor_kernel_class : w₂ ≠ 0 ∧
    tensorRelationEnd M (piRelationPair (fun _ : Fin 3 => A) (fun _ => upperPair)) w₂ = 0 := by
  refine ⟨w₂_nonzero, ?_⟩
  rw [finite_upper_tensor_action_zero, LinearMap.zero_apply]

/-- **The corresponding original class is outside the original quotient-action kernel.**

Work over ℤ with I=Fin3, V=Fin2→ℤ, A=diag(8,4).toLin′, M=ZMod2 and X_i=upperPair. Put
J_3=coefficientRange M(range(LinearMap.piMap(fun i=>A))) and Q_3=(M⊗_ℤ(I→V))/J_3. Let n_2=Pi.single
2 g_1 and w_2=[1_M⊗n_2]. Its third component is the original nonzero one-factor class [1_M⊗g_1].

[n_2]∉ker(relationQuotientEnd(Φ(X))) before tensoring, since its third component maps to the
original nonzero [2g_0].

Source: derived here.
-/
theorem original_third_class_not_kernel :
    (Submodule.Quotient.mk n₂ : (Fin 3 → V) ⧸
      LinearMap.range (LinearMap.piMap (fun _ : Fin 3 => A))) ∉
        (relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) (fun _ => upperPair))).ker := by
  intro hq
  have h := LinearMap.congr_fun
    (piRelationQuotientChart_action (fun _ : Fin 3 => A) (fun _ => upperPair))
      (Submodule.Quotient.mk n₂)
  have h₂ := congrFun h (2 : Fin 3)
  have hv : n₂ (2 : Fin 3) = gen1 := Pi.single_eq_same _ _
  change relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) (fun _ => upperPair))
    (Submodule.Quotient.mk n₂) = 0 at hq
  have hz : relationQuotientEnd upperPair (Submodule.Quotient.mk gen1) = (0 : C) := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, map_zero,
      piRelationQuotientChart_mk, hv] using h₂.symm
  rw [upper_quotient_gen1] at hz
  exact twice_gen0_class_nonzero hz

/-- **The actual coefficient module in the finite product example is nonflat.**

Work over ℤ with I=Fin3, V=Fin2→ℤ, A=diag(8,4).toLin′, M=ZMod2 and X_i=upperPair. Put
J_3=coefficientRange M(range(LinearMap.piMap(fun i=>A))) and Q_3=(M⊗_ℤ(I→V))/J_3. Let n_2=Pi.single
2 g_1 and w_2=[1_M⊗n_2]. Its third component is the original nonzero one-factor class [1_M⊗g_1].

¬Module.Flat ℤ M, using the original regular-principal coefficient probe for the actual module
M=ZMod2.

Source: derived here.
-/
theorem actual_coefficient_nonflat : ¬ Module.Flat ℤ M :=
  NonflatIntegralPrincipalRelationControls.actual_principal_probe_nonflat

end MathlibExtTest.FinitePiRelationNonflat
