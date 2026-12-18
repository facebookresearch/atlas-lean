/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationCoefficientKernels
public import MathlibExtTest.LinearAlgebra.Quotient.IntegralTwoRelationQuotientControls

/-!
# Actual three-factor integral ordered quotient actions

The original one-factor integral controls are placed in an actual Fin3 relation product. The earned indexed quotient chart detects the preserved noncommutative End order.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.FinitePiRelationInteger

open MathlibExt.FiniteRelationCoefficient MathlibExt.PiRelationCoefficient
open IntegralTwoRelationEndPairs IntegralTwoRelationQuotientControls

/-- **Actual three-factor integral presentation quotient.**

Work over ℤ with I=Fin 3, V=Fin 2→ℤ, A=diag(8,4).toLin′ and g_0,g_1 the original coordinate
generators. Every presentation component is A:V→_ℤ V. Put C_3=(I→V)/range(LinearMap.piMap(fun
i=>A)), X_i=upperPair, Y_i=lowerPair and q_0=[(g_0)_i]. The original one-factor ordered quotient
controls are reused as called providers.

C_3 is the original quotient of the dependent indexed relation map, with its native chart
c_3:C_3≃_ℤ(I→C).

Source: derived here.
-/
abbrev C₃ := ((Fin 3 → V) ⧸ LinearMap.range (LinearMap.piMap (fun _ : Fin 3 => A)))

/-- **Original three-factor upper coefficient family.**

Work over ℤ with I=Fin 3, V=Fin 2→ℤ, A=diag(8,4).toLin′ and g_0,g_1 the original coordinate
generators. Every presentation component is A:V→_ℤ V. Put C_3=(I→V)/range(LinearMap.piMap(fun
i=>A)), X_i=upperPair, Y_i=lowerPair and q_0=[(g_0)_i]. The original one-factor ordered quotient
controls are reused as called providers.

X_i=upperPair for every i∈Fin3, preserving its original relation companion.

Source: derived here.
-/
def X : ∀ _ : Fin 3, relationEndPairs A := fun _ => upperPair

/-- **Original three-factor lower coefficient family.**

Work over ℤ with I=Fin 3, V=Fin 2→ℤ, A=diag(8,4).toLin′ and g_0,g_1 the original coordinate
generators. Every presentation component is A:V→_ℤ V. Put C_3=(I→V)/range(LinearMap.piMap(fun
i=>A)), X_i=upperPair, Y_i=lowerPair and q_0=[(g_0)_i]. The original one-factor ordered quotient
controls are reused as called providers.

Y_i=lowerPair for every i∈Fin3, with its original relation companion.

Source: derived here.
-/
def Y : ∀ _ : Fin 3, relationEndPairs A := fun _ => lowerPair

/-- **Original diagonal quotient class in three factors.**

Work over ℤ with I=Fin 3, V=Fin 2→ℤ, A=diag(8,4).toLin′ and g_0,g_1 the original coordinate
generators. Every presentation component is A:V→_ℤ V. Put C_3=(I→V)/range(LinearMap.piMap(fun
i=>A)), X_i=upperPair, Y_i=lowerPair and q_0=[(g_0)_i]. The original one-factor ordered quotient
controls are reused as called providers.

q_0=[(g_0)_i]∈C_3. No separate finite approximation of the quotient is introduced.

Source: derived here.
-/
def q₀ : C₃ := Submodule.Quotient.mk (fun _ : Fin 3 => gen0)

/-- **Actual three-factor upper/lower ordered action has a nonzero component.**

Work over ℤ with I=Fin 3, V=Fin 2→ℤ, A=diag(8,4).toLin′ and g_0,g_1 the original coordinate
generators. Every presentation component is A:V→_ℤ V. Put C_3=(I→V)/range(LinearMap.piMap(fun
i=>A)), X_i=upperPair, Y_i=lowerPair and q_0=[(g_0)_i]. The original one-factor ordered quotient
controls are reused as called providers.

c_3(relationQuotientEnd(Φ(X)Φ(Y))(q_0))_0=[2g_0] in C=V/range A.

Source: derived here.
-/
theorem upper_lower_component :
    piRelationQuotientChart (fun _ : Fin 3 => A)
      (relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) X *
        piRelationPair (fun _ : Fin 3 => A) Y) q₀) 0 =
      (Submodule.Quotient.mk ((2 : ℤ) • gen0) : C) := by
  rw [← (piRelationPairRingHom (fun _ : Fin 3 => A)).map_mul]
  change piRelationQuotientChart (fun _ : Fin 3 => A)
    (relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) (X * Y)) q₀) 0 = _
  have h := LinearMap.congr_fun
    (piRelationQuotientChart_action (fun _ : Fin 3 => A) (X * Y)) q₀
  have h₀ := congrFun h (0 : Fin 3)
  have hv : piRelationQuotientChart (fun _ : Fin 3 => A)
      (relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) (X * Y)) q₀) 0 =
      relationQuotientEnd (upperPair * lowerPair) (Submodule.Quotient.mk gen0) := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, q₀,
      piRelationQuotientChart_mk, X, Y] using h₀
  exact hv.trans upper_lower_quotient_gen0

/-- **Reversing the actual three-factor coefficient order kills that component.**

Work over ℤ with I=Fin 3, V=Fin 2→ℤ, A=diag(8,4).toLin′ and g_0,g_1 the original coordinate
generators. Every presentation component is A:V→_ℤ V. Put C_3=(I→V)/range(LinearMap.piMap(fun
i=>A)), X_i=upperPair, Y_i=lowerPair and q_0=[(g_0)_i]. The original one-factor ordered quotient
controls are reused as called providers.

c_3(relationQuotientEnd(Φ(Y)Φ(X))(q_0))_0=0, with the same original q_0 and native chart.

Source: derived here.
-/
theorem lower_upper_component :
    piRelationQuotientChart (fun _ : Fin 3 => A)
      (relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) Y *
        piRelationPair (fun _ : Fin 3 => A) X) q₀) 0 = (0 : C) := by
  rw [← (piRelationPairRingHom (fun _ : Fin 3 => A)).map_mul]
  change piRelationQuotientChart (fun _ : Fin 3 => A)
    (relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) (Y * X)) q₀) 0 = _
  have h := LinearMap.congr_fun
    (piRelationQuotientChart_action (fun _ : Fin 3 => A) (Y * X)) q₀
  have h₀ := congrFun h (0 : Fin 3)
  have hv : piRelationQuotientChart (fun _ : Fin 3 => A)
      (relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) (Y * X)) q₀) 0 =
      relationQuotientEnd (lowerPair * upperPair) (Submodule.Quotient.mk gen0) := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, q₀,
      piRelationQuotientChart_mk, X, Y] using h₀
  exact hv.trans lower_upper_quotient_gen0

/-- **The actual three-factor coupled quotient products are unequal.**

Work over ℤ with I=Fin 3, V=Fin 2→ℤ, A=diag(8,4).toLin′ and g_0,g_1 the original coordinate
generators. Every presentation component is A:V→_ℤ V. Put C_3=(I→V)/range(LinearMap.piMap(fun
i=>A)), X_i=upperPair, Y_i=lowerPair and q_0=[(g_0)_i]. The original one-factor ordered quotient
controls are reused as called providers.

relationQuotientEnd(Φ(X)Φ(Y))≠relationQuotientEnd(Φ(Y)Φ(X)); the original [2g_0]≠0 component
witnesses the inequality.

Source: derived here.
-/
theorem actual_three_factor_order_unequal :
    relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) X *
      piRelationPair (fun _ : Fin 3 => A) Y) ≠
    relationQuotientEnd (piRelationPair (fun _ : Fin 3 => A) Y *
      piRelationPair (fun _ : Fin 3 => A) X) := by
  intro h
  have hq := congrArg (fun f =>
    piRelationQuotientChart (fun _ : Fin 3 => A) (f q₀) (0 : Fin 3)) h
  rw [upper_lower_component, lower_upper_component] at hq
  exact twice_gen0_class_nonzero hq

end MathlibExtTest.FinitePiRelationInteger
