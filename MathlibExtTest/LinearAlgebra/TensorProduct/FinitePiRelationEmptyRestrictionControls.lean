/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationIndexRestriction
public import MathlibExtTest.LinearAlgebra.TensorProduct.FinitePiRelationNonflatKernelControls

/-!
# Actual empty and noninjective finite relation restriction

The empty-index cases use their native zero-module meaning. A genuine finite factor restriction kills a detected original nonzero tensor class, so no injectivity of arbitrary index restriction is claimed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.FinitePiRelationEmptyAndRestriction

open MathlibExt.FiniteRelationCoefficient MathlibExt.PiRelationCoefficient
open IntegralTwoRelationEndPairs NonflatTwoRelationTensorControls
open FinitePiRelationNonflat

/-- **The actual empty indexed relation quotient is a zero module.**

Over ℤ use the empty family of maps A:V→_ℤ V, where V=Fin2→ℤ and A=diag(8,4).toLin′. The native
empty dependent product and its relation quotient are the original zero-module edge case, and
M=ZMod2 remains the actual coefficient module.

The quotient of the original Empty-indexed relation map is subsingleton, by its earned original
quotient chart.

Source: derived here.
-/
theorem empty_relation_quotient_subsingleton :
    Subsingleton ((Empty → V) ⧸ LinearMap.range (LinearMap.piMap (fun _ : Empty => A))) := by
  refine ⟨fun x y => ?_⟩
  apply (piRelationQuotientChart (fun _ : Empty => A)).injective
  exact Subsingleton.elim _ _

/-- **The actual empty finite tensor relation quotient is a zero module.**

Over ℤ use the empty family of maps A:V→_ℤ V, where V=Fin2→ℤ and A=diag(8,4).toLin′. The native
empty dependent product and its relation quotient are the original zero-module edge case, and
M=ZMod2 remains the actual coefficient module.

Its original tensor coefficient-range quotient is subsingleton, by native finite tensor/Pi
interchange for Empty.

Source: derived here.
-/
theorem empty_tensor_relation_quotient_subsingleton :
    Subsingleton ((M ⊗[ℤ] (Empty → V)) ⧸
      MathlibExt.TensorCoefficientQuotient.coefficientRange M
        (LinearMap.range (LinearMap.piMap (fun _ : Empty => A)))) := by
  refine ⟨fun x y => ?_⟩
  apply (finitePiTensorQuotientChart M (fun _ : Empty => A)).injective
  exact Subsingleton.elim _ _

/-- **Actual finite index restriction kills the third-factor tensor class.**

Work over ℤ with I=Fin3, V=Fin2→ℤ, A=diag(8,4).toLin′, M=ZMod2 and X_i=upperPair. Put
J_3=coefficientRange M(range(LinearMap.piMap(fun i=>A))) and Q_3=(M⊗_ℤ(I→V))/J_3. Let n_2=Pi.single
2 g_1 and w_2=[1_M⊗n_2]. Its third component is the original nonzero one-factor class [1_M⊗g_1]. Let
r:Fin1→Fin3 be the constant index0. Its actual tensor index map selects the first factor and retains
the original coefficient-range quotients.

T_{q_r}(w_2)=0, because the original representative n_2 is zero at every selected factor.

Source: derived here.
-/
theorem first_factor_restriction_kills_third :
    finitePiTensorIndexMap (M := M) (fun _ : Fin 1 => (0 : Fin 3))
      (fun _ : Fin 3 => A) w₂ = 0 := by
  have hzero : (fun _ : Fin 1 => n₂ (0 : Fin 3)) = 0 := by
    funext k
    exact Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2)
  simp only [w₂, finitePiTensorIndexMap_mk_tmul, hzero, TensorProduct.tmul_zero,
    Submodule.Quotient.mk_zero]

/-- **Actual finite tensor index restriction is not injective.**

Work over ℤ with I=Fin3, V=Fin2→ℤ, A=diag(8,4).toLin′, M=ZMod2 and X_i=upperPair. Put
J_3=coefficientRange M(range(LinearMap.piMap(fun i=>A))) and Q_3=(M⊗_ℤ(I→V))/J_3. Let n_2=Pi.single
2 g_1 and w_2=[1_M⊗n_2]. Its third component is the original nonzero one-factor class [1_M⊗g_1]. Let
r:Fin1→Fin3 be the constant index0. Its actual tensor index map selects the first factor and retains
the original coefficient-range quotients.

T_{q_r} is not injective, since its original nonzero class w_2 has the same image as zero.

Source: derived here.
-/
theorem actual_finite_restriction_not_injective :
    ¬ Function.Injective
      (finitePiTensorIndexMap (M := M) (fun _ : Fin 1 => (0 : Fin 3))
        (fun _ : Fin 3 => A)) := by
  intro hi
  exact w₂_nonzero (hi (first_factor_restriction_kills_third.trans (map_zero _).symm))

end MathlibExtTest.FinitePiRelationEmptyAndRestriction
