/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A cofactor test for the sensitivity of an implicit function

An input that changes just one equation selects one column of the inverse Jacobian.
The two indices need not agree: deleting the input *row* and output *column* is essential.
-/

@[expose] public section

open Matrix Filter
open scoped Topology ContDiff

/-- Suppose `F(t,x)` is `Cᵐ` at `(t₀,x₀)` for `m ≠ 0`, its partial Jacobian `A` in `x` is
    nonsingular, and its derivative in `t` there is supported in row `p` with nonzero value `b`.
    The level set through `(t₀,x₀)` is locally the graph of a function `g` that is `Cᵐ` at `t₀`
    (`ContDiffAt`; for `m = ∞` this does not assert smoothness on one common neighborhood).
    For every output coordinate `j`, its derivative vanishes at `t₀` exactly when the minor
    deleting row `p` and column `j` has determinant zero. Indices are zero-based.

Sources: J. Jin and G. A. Rempala, “Infinitesimal homeostasis in mass-action systems”,
J. Math. Biol. 92, 35 (2026), proofs of Theorems 4.7 and 4.13,
https://doi.org/10.1007/s00285-026-02352-y. The smooth level-set form is derived here. -/
theorem ContDiffAt.exists_implicit_deriv_eq_zero_iff_minor {n : ℕ}
    {F : ℝ × (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} {t₀ : ℝ} {x₀ : Fin (n + 1) → ℝ}
    {m : ℕ∞ω} (hF : ContDiffAt ℝ m F (t₀, x₀)) (hm : m ≠ 0) (p : Fin (n + 1)) {b : ℝ}
    (hb : b ≠ 0)
    (ht : HasDerivAt (fun t => F (t, x₀)) (Pi.single p b) t₀)
    (hA : (fderiv ℝ (fun x => F (t₀, x)) x₀).toLinearMap.toMatrix'.det ≠ 0) :
    ∃ g : ℝ → Fin (n + 1) → ℝ, g t₀ = x₀ ∧ ContDiffAt ℝ m g t₀ ∧
      (∀ᶠ z in 𝓝 (t₀, x₀), F z = F (t₀, x₀) ↔ g z.1 = z.2) ∧
      (∀ᶠ t in 𝓝 t₀, F (t, g t) = F (t₀, x₀)) ∧ ∀ j,
        deriv (fun t => g t j) t₀ = 0 ↔
          ((fderiv ℝ (fun x => F (t₀, x)) x₀).toLinearMap.toMatrix'.submatrix
            p.succAbove j.succAbove).det = 0 := by
  let L := fderiv ℝ F (t₀, x₀)
  let S := fderiv ℝ (fun x => F (t₀, x)) x₀
  let A := S.toLinearMap.toMatrix'
  have hL : HasFDerivAt F L (t₀, x₀) := (hF.differentiableAt hm).hasFDerivAt
  have hS : S = L ∘L .inr ℝ ℝ (Fin (n + 1) → ℝ) :=
    (hL.comp x₀ (hasFDerivAt_prodMk_right t₀ x₀)).fderiv
  have hunit : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hA)
  have hmv : A.mulVec = S := funext (LinearMap.toMatrix'_mulVec S.toLinearMap)
  have hbij : Function.Bijective S := hmv ▸
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hunit, Matrix.mulVec_surjective_iff_isUnit.mpr hunit⟩
  have hinv : (L ∘L .inr ℝ ℝ (Fin (n + 1) → ℝ)).IsInvertible := by
    rw [← hS]
    exact ⟨(LinearEquiv.ofBijective S.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩
  let g := hF.implicitFunction hm hinv
  have hbase : g t₀ = x₀ := hF.implicitFunction_apply_self hm hinv
  have hg : ContDiffAt ℝ m g t₀ := hF.contDiffAt_implicitFunction hm hinv
  have hlevel : ∀ᶠ t in 𝓝 t₀, F (t, g t) = F (t₀, x₀) :=
    hF.eventually_apply_implicitFunction hm hinv
  refine ⟨g, hbase, hg, hF.eventually_apply_eq_iff_implicitFunction hm hinv, hlevel, ?_⟩
  have dg := (hg.differentiableAt hm).hasDerivAt
  have htotal : L (1, deriv g t₀) = 0 := by
    have hc := hL.comp_hasDerivAt_of_eq t₀ ((hasDerivAt_id t₀).prodMk dg) (by simp [hbase])
    exact hc.unique ((hasDerivAt_const t₀ (F (t₀, x₀))).congr_of_eventuallyEq hlevel)
  have hinput : L (1, 0) = Pi.single p b :=
    (hL.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀))).unique ht
  have hsum : L (1, 0) + L (0, deriv g t₀) = 0 := by simpa [← map_add] using htotal
  have heq : A *ᵥ deriv g t₀ = -Pi.single p b := by
    rw [hmv, hS]
    exact eq_neg_of_add_eq_zero_right (hinput ▸ hsum)
  have hadj := congrArg A.adjugate.mulVec heq
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_neg] at hadj
  intro j
  have hcoord := congrFun hadj j
  have hj := (hasDerivAt_pi.mp dg j).deriv
  change A.det * deriv g t₀ j = -((A.adjugate j) ⬝ᵥ Pi.single p b) at hcoord
  rw [dotProduct_single, Matrix.adjugate_fin_succ_eq_det_submatrix] at hcoord
  have hz := congrArg (fun z : ℝ => z = 0) hcoord
  have hdet : LinearMap.det S.toLinearMap ≠ 0 := by simpa [S] using hA
  simpa [hj, A, S, hdet, hb] using (Iff.of_eq hz)
