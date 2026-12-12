/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Evaluation on finite lists of vectors and functionals

Recording the values of one functional on a list of vectors gives a map from the dual to a
coordinate space. Recording the values of a list of functionals on one vector gives a map from
the original space instead. For each map, injectivity detects spanning and surjectivity detects
linear independence of the list. In finite dimensions this also computes the dimension of the
common kernel of an independent list of functionals.
-/

@[expose] public section

namespace Module

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}

-- In dual coordinates, the transpose of the linear-combination map records evaluations.
private theorem pi_eval_eq_comp_dualMap (v : Fin m → V) :
    (LinearMap.pi fun i ↦ Dual.eval K V (v i)) =
      (Pi.basisFun K (Fin m)).dualBasis.equivFun.toLinearMap ∘ₗ
        (Fintype.linearCombination K v).dualMap := by
  ext φ i
  simp [Basis.dualBasis_equivFun]

-- Conversely, transposing a tuple of functionals forms their linear combinations.
private theorem linearCombination_eq_dualMap_comp (φ : Fin m → Dual K V) :
    Fintype.linearCombination K φ =
      (LinearMap.pi φ).dualMap ∘ₗ
        (Pi.basisFun K (Fin m)).dualBasis.equivFun.symm.toLinearMap := by
  ext a x
  simp [Basis.equivFun_symm_apply, Fintype.linearCombination_apply]

/-- **A spanning list determines each functional by its values.** Let $V$ be a vector space over
a field $K$, with algebraic dual $V^*$. For a finite list $(v_i)_{i=1}^m$ in $V$, its span is
$V$ if and only if $V^* \to K^m$, $f \mapsto (f(v_i))_{i=1}^m$, is injective.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
Exercise 24(a) in Section 3F, p. 117 (https://linear.axler.net/LADR4e.pdf#page=131), for
finite-dimensional real or complex spaces (chapter assumptions, p. 51). The extension to
arbitrary dimension and arbitrary fields is derived here. -/
theorem span_range_eq_top_iff_injective_pi_eval (v : Fin m → V) :
    Submodule.span K (Set.range v) = ⊤ ↔
      Function.Injective (LinearMap.pi fun i ↦ Dual.eval K V (v i)) := by
  rw [pi_eval_eq_comp_dualMap, LinearMap.coe_comp, LinearEquiv.coe_coe,
    (LinearEquiv.injective _).of_comp_iff, dualMap_injective_iff, ← range_eq_top,
    Fintype.range_linearCombination]

/-- **Prescribing functional values on an independent list.** Let $V$ be a vector space over a
field $K$, with algebraic dual $V^*$. A finite list $(v_i)_{i=1}^m$ in $V$ is linearly independent
if and only if the evaluation map $V^* \to K^m$, $f \mapsto (f(v_i))_{i=1}^m$, is surjective.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
Exercise 24(b) in Section 3F, p. 117 (https://linear.axler.net/LADR4e.pdf#page=131), for
finite-dimensional real or complex spaces (chapter assumptions, p. 51). The extension to
arbitrary dimension and arbitrary fields is derived here. -/
theorem linearIndependent_iff_surjective_pi_eval (v : Fin m → V) :
    LinearIndependent K v ↔
      Function.Surjective (LinearMap.pi fun i ↦ Dual.eval K V (v i)) := by
  rw [pi_eval_eq_comp_dualMap, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.Surjective.of_comp_iff' (LinearEquiv.bijective _), dualMap_surjective_iff,
    linearIndependent_iff_injective_fintypeLinearCombination]

/-- **Testing whether a finite list of functionals spans the dual.** Let $V$ be a vector space
over a field $K$, with algebraic dual $V^*$. A finite list $(f_i)_{i=1}^m$ in $V^*$ spans $V^*$
if and only if $V \to K^m$, $x \mapsto (f_i(x))_{i=1}^m$, is injective.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
Exercise 25(a) in Section 3F, p. 117 (https://linear.axler.net/LADR4e.pdf#page=131), for
finite-dimensional real or complex spaces (chapter assumptions, p. 51). The extension to
arbitrary dimension and arbitrary fields is derived here. -/
theorem span_range_eq_top_iff_injective_pi (φ : Fin m → Dual K V) :
    Submodule.span K (Set.range φ) = ⊤ ↔ Function.Injective (LinearMap.pi φ) := by
  rw [← dualMap_surjective_iff, ← Fintype.range_linearCombination, range_eq_top,
    linearCombination_eq_dualMap_comp, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.Surjective.of_comp_iff _ (LinearEquiv.surjective _)]

/-- **Prescribing the joint values of independent functionals.** Let $V$ be a vector space over
a field $K$, with algebraic dual $V^*$. A finite list $(f_i)_{i=1}^m$ in $V^*$ is linearly
independent if and only if $V \to K^m$, $x \mapsto (f_i(x))_{i=1}^m$, is surjective.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
Exercise 25(b) in Section 3F, p. 117 (https://linear.axler.net/LADR4e.pdf#page=131), for
finite-dimensional real or complex spaces (chapter assumptions, p. 51). The extension to
arbitrary dimension and arbitrary fields is derived here. -/
theorem linearIndependent_iff_surjective_pi (φ : Fin m → Dual K V) :
    LinearIndependent K φ ↔ Function.Surjective (LinearMap.pi φ) := by
  rw [← dualMap_injective_iff, linearIndependent_iff_injective_fintypeLinearCombination,
    linearCombination_eq_dualMap_comp, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.Injective.of_comp_iff' _ (LinearEquiv.bijective _)]

/-- **Dimension of the common kernel of independent functionals.** Let $V$ be a finite-dimensional
vector space over a field $K$. For a linearly independent list $f_1,\ldots,f_m$ in its algebraic
dual, $\dim (\bigcap_{i=1}^m \ker f_i) = \dim V-m$, with subtraction in the natural numbers.
The empty intersection denotes $V$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
Exercise 28 in Section 3F, p. 117 (https://linear.axler.net/LADR4e.pdf#page=131), for real or
complex scalars (chapter assumptions, p. 51). The extension to arbitrary fields is derived here. -/
theorem finrank_iInf_ker_of_linearIndependent [FiniteDimensional K V] {φ : Fin m → Dual K V}
    (h : LinearIndependent K φ) :
    finrank K ↥(⨅ i, ker (φ i)) = finrank K V - m := by
  have hsurj := (linearIndependent_iff_surjective_pi φ).mp h
  have hrn := (LinearMap.pi φ).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hsurj, finrank_top, finrank_fin_fun] at hrn
  rw [← ker_pi]
  omega

end Module
