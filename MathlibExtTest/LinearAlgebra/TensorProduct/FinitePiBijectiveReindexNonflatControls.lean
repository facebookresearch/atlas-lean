/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.PiBijectiveRelationTensorReindex
public import MathlibExtTest.LinearAlgebra.TensorProduct.FinitePiRelationEmptyRestrictionControls
public import Mathlib.Logic.Equiv.Basic

/-!
# Actual nonflat finite tensor classes under bijective reindexing

The original nonzero third-factor class is transported through the actual
quotient isomorphism swapping factors zero and two. Its first original factor
is now detected as nonzero, so the actual first-factor restriction retains it.
The coefficient module is the original nonflat ZMod2, and no exactness of
tensoring is inferred from this isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.FinitePiBijectiveReindexNonflat

open MathlibExt.FiniteRelationCoefficient MathlibExt.PiRelationCoefficient
open MathlibExt.PiRelationReindex
open IntegralTwoRelationEndPairs NonflatTwoRelationTensorControls
open FinitePiRelationNonflat

/-- **Actual finite permutation of the original relation factors.**
**Local data.** Work over \(\mathbb Z\) with \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\). Here \(e=\operatorname{swap}(0,2)\), \(w_2=[1_M\otimes\operatorname{Pi.single}(2,g_1)]\), and
\(v_0=\rho_{M,e}(w_2)\).

Over \(\mathbb Z\), use \(I=\operatorname{Fin}3\), \(V=\operatorname{Fin}2\to\mathbb Z\),
\(A=\operatorname{diag}(8,4):V\to_{\mathbb Z}V\) in every factor and
\(M=\mathbb Z/2\mathbb Z\). The native permutation \(e\) exchanges factors zero
and two and fixes factor one.

Source: derived here.
-/
def e : Fin 3 ≃ Fin 3 := Equiv.swap 0 2

/-- **The actual finite permutation selects the original third factor first.**
**Local data.** Work over \(\mathbb Z\) with \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\). Here \(e=\operatorname{swap}(0,2)\), \(w_2=[1_M\otimes\operatorname{Pi.single}(2,g_1)]\), and
\(v_0=\rho_{M,e}(w_2)\).

For the native swap \(e\) of the original three relation factors, \(e(0)=2\).

Source: derived here.
-/
@[simp]
theorem e_zero : e (0 : Fin 3) = 2 := by simp only [e, Equiv.swap_apply_left]

/-- **Original nonflat tensor class after bijective factor transport.**
**Local data.** Work over \(\mathbb Z\) with \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\). Here \(e=\operatorname{swap}(0,2)\), \(w_2=[1_M\otimes\operatorname{Pi.single}(2,g_1)]\), and
\(v_0=\rho_{M,e}(w_2)\).

Let \(Q_3=(M\otimes_{\mathbb Z}(I\to V))/J_3\) be the original coefficient-range
quotient, \(n_2=\operatorname{Pi.single}(2,g_1)\) and \(w_2=[1_M\otimes n_2]\).
Define \(v_0=\rho_{M,e}(w_2)\) through the earned original tensor quotient
isomorphism. It belongs to the original reindexed quotient, which here is \(Q_3\).

Source: derived here.
-/
def v₀ : Q₃ := piReindexTensorQuotientIso (M := M) e (fun _ : Fin 3 => A) w₂

/-- **The actual bijective transport preserves the nonzero class.**
**Local data.** Work over \(\mathbb Z\) with \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\). Here \(e=\operatorname{swap}(0,2)\), \(w_2=[1_M\otimes\operatorname{Pi.single}(2,g_1)]\), and
\(v_0=\rho_{M,e}(w_2)\).

For \(v_0=\rho_{M,e}(w_2)\), one has \(v_0\ne0\). The input \(w_2\ne0\)
was detected on its original third factor, and the earned linear isomorphism
has an actual native inverse.

Source: derived here.
-/
theorem v₀_nonzero : v₀ ≠ 0 := by
  intro hv
  change piReindexTensorQuotientIso (M := M) e (fun _ : Fin 3 => A) w₂ = 0 at hv
  have h := (piReindexTensorQuotientIso (M := M) e (fun _ : Fin 3 => A)).injective
    (hv.trans (map_zero _).symm)
  exact w₂_nonzero h

/-- **Original first-factor value of the transported tensor class.**
**Local data.** Work over \(\mathbb Z\) with \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\). Here \(e=\operatorname{swap}(0,2)\), \(w_2=[1_M\otimes\operatorname{Pi.single}(2,g_1)]\), and
\(v_0=\rho_{M,e}(w_2)\).

Let \(c_{M,3}\) be the earned finite tensor/Pi quotient chart and
\(Q=(M\otimes_{\mathbb Z}V)/J\) the original one-factor quotient.
Then \(c_{M,3}(v_0)_0=[1_M\otimes g_1]\) in \(Q\), using \(e(0)=2\).

Source: derived here.
-/
theorem v₀_first_component :
    finitePiTensorQuotientChart M (fun _ : Fin 3 => A) v₀ (0 : Fin 3) =
      (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) := by
  have h := LinearMap.congr_fun
    (piReindexTensorQuotientIso_finite_chart (M := M) e (fun _ : Fin 3 => A)) w₂
  have h₀ := congrFun h (0 : Fin 3)
  have hn : n₂ (2 : Fin 3) = gen1 := Pi.single_eq_same _ _
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, v₀,
    originalPiReindex_apply, e_zero, w₂, finitePiTensorQuotientChart_mk_tmul, hn] using h₀

/-- **The actual first-factor restriction retains the transported class.**
**Local data.** Work over \(\mathbb Z\) with \(I=\operatorname{Fin}3\),
\(V=\operatorname{Fin}2\to\mathbb Z\), \(A=\operatorname{diag}(8,4)\), and \(M=\mathbb Z/2\mathbb
Z\). Here \(e=\operatorname{swap}(0,2)\), \(w_2=[1_M\otimes\operatorname{Pi.single}(2,g_1)]\), and
\(v_0=\rho_{M,e}(w_2)\).

Let \(r:\operatorname{Fin}1\to\operatorname{Fin}3\) be constantly zero and
\(T_{q_r}\) its original tensor quotient restriction. The original one-factor
detector gives \(T_{q_r}(v_0)\ne0\), although it kills the original \(w_2\).

Source: derived here.
-/
theorem first_factor_of_permuted_class_nonzero :
    finitePiTensorIndexMap (M := M) (fun _ : Fin 1 => (0 : Fin 3))
      (fun _ : Fin 3 => A) v₀ ≠ 0 := by
  intro hzero
  have hc := congrArg (fun q =>
    finitePiTensorQuotientChart M (fun _ : Fin 1 => A) q (0 : Fin 1)) hzero
  have hn : n₂ (2 : Fin 3) = gen1 := Pi.single_eq_same _ _
  have hv : v₀ = Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ]
      originalPiReindex (R := ℤ) (fun _ : Fin 3 => V) e n₂) := by
    exact piReindexTensorQuotientIso_mk_tmul (M := M) e
      (fun _ : Fin 3 => A) (1 : M) n₂
  have hz : (Submodule.Quotient.mk ((1 : M) ⊗ₜ[ℤ] gen1) : Q) = 0 := by
    simpa only [hv, finitePiTensorIndexMap_mk_tmul, finitePiTensorQuotientChart_mk_tmul,
      originalPiReindex_apply, e_zero, hn, map_zero, Pi.zero_apply] using hc
  exact tensor_gen1_class_nonzero hz

end MathlibExtTest.FinitePiBijectiveReindexNonflat
