/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness for the screened Neumann equation

The zeroth-order term controls the constant spatial mode, without a connectedness or a
mean-zero constraint. The energy proof uses test functions that need not vanish at the boundary.
-/

@[expose] public section

open MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace

namespace ScreenedNeumann

local notation:max "Space" n:arg => EuclideanSpace ℝ (Fin n)

/-- **Screened Neumann pairing.** For a set `Ω ⊆ ℝⁿ`, real `b` and real-valued fields `v,φ`,
this is `∫_Ω (⟪∇v,∇φ⟫ + b v φ) dx`, with gradients taken in the ambient Euclidean space.
No boundary vanishing condition is imposed on `φ`. The Bochner integral is zero for a
nonintegrable integrand; the gradient is zero at a point without a derivative.

Sources: Y. Li, H. Liu and C. W. K. Lo, arXiv:2509.04850v1, (1.18),
https://arxiv.org/abs/2509.04850v1. This is the weak pairing of the elliptic signal operator
`-Δ + b` with homogeneous Neumann data, derived here. -/
noncomputable def pairing {n : ℕ} (Ω : Set (Space n)) (b : ℝ) (v φ : Space n → ℝ) : ℝ :=
  ∫ x in Ω, ⟪gradient v x, gradient φ x⟫_ℝ + b * v x * φ x

private theorem continuous_grad {n : ℕ} {v : Space n → ℝ} (hv : ContDiff ℝ 1 v) :
    Continuous (gradient v) :=
  (toDual ℝ (Space n)).symm.continuous.comp (hv.continuous_fderiv one_ne_zero)

/-- **Uniqueness from screened Neumann pairings.**
Suppose `Ω ⊆ ℝⁿ` is open and bounded, `b > 0`, and the real fields `v,w` are `C¹` on `ℝⁿ`.
If their pairings `∫_Ω (⟪∇v,∇φ⟫ + b v φ)` and `∫_Ω (⟪∇w,∇φ⟫ + b w φ)` agree for every
ambient `C¹` test function `φ`, then `v=w` pointwise on `Ω`.

Sources: Y. Li, H. Liu and C. W. K. Lo, arXiv:2509.04850v1, (1.18),
https://arxiv.org/abs/2509.04850v1. The energy argument for the weak signal equation is
derived here, using `φ = v-w`. -/
theorem eqOn_of_pairing_eq {n : ℕ} {Ω : Set (Space n)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {b : ℝ} (hb : 0 < b) {v w : Space n → ℝ}
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (heq : ∀ φ : Space n → ℝ, ContDiff ℝ 1 φ → pairing Ω b v φ = pairing Ω b w φ) :
    EqOn v w Ω := by
  let z := v - w
  have hz : ContDiff ℝ 1 z := hv.sub hw
  have hg (x : Space n) : gradient z x = gradient v x - gradient w x := by
    simp only [z, gradient, fderiv_sub (hv.differentiable one_ne_zero x)
      (hw.differentiable one_ne_zero x), map_sub]
  let term (f : Space n → ℝ) (x : Space n) :=
    ⟪gradient f x, gradient z x⟫_ℝ + b * f x * z x
  have hterm {f : Space n → ℝ} (hf : ContDiff ℝ 1 f) : IntegrableOn (term f) Ω := by
    have hc : Continuous (term f) := ((continuous_grad hf).inner (continuous_grad hz)).add
      ((continuous_const.mul hf.continuous).mul hz.continuous)
    exact (hc.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hzero := sub_eq_zero.mpr (heq z hz)
  change (∫ x in Ω, term v x) - (∫ x in Ω, term w x) = 0 at hzero
  rw [← integral_sub (hterm hv) (hterm hw)] at hzero
  have energy (x : Space n) : term v x - term w x = ‖gradient z x‖ ^ 2 + b * z x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hg x, inner_sub_left]
    dsimp [term, z]
    rw [show gradient (v - w) x = gradient v x - gradient w x from hg x]
    ring
  have hnon : 0 ≤ fun x => term v x - term w x := fun x => by
    change 0 ≤ term v x - term w x
    rw [energy x]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hb.le (sq_nonneg _))
  have hae := (integral_eq_zero_iff_of_nonneg hnon ((hterm hv).sub (hterm hw))).mp hzero
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ hopen hv.continuous.continuousOn
    hw.continuous.continuousOn
  filter_upwards [hae] with x hx
  change term v x - term w x = 0 at hx
  rw [energy] at hx
  have hsq : b * z x ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖gradient z x‖])
    (mul_nonneg hb.le (sq_nonneg _))
  have hdiff : z x = 0 := by nlinarith [(mul_eq_zero.mp hsq).resolve_left hb.ne']
  exact sub_eq_zero.mp hdiff

end ScreenedNeumann
