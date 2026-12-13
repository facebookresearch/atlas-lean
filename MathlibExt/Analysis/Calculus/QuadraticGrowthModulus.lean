/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.Hessian
public import MathlibExt.Analysis.Calculus.StrictLocalMinHessian
import MathlibExt.Analysis.Calculus.TaylorLittleoRemainder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Optimal local quadratic growth

After subtracting the tangent approximation, the sharp local quadratic lower coefficient of
a twice continuously differentiable function is determined by its second derivative at the
base point. In nonzero finite dimension a direction of least curvature exists. The sharp
coefficient is a supremum: the lower bound at that coefficient need not hold on any neighborhood.
-/

public section

open Filter Metric Set MetaMathlibExt
open MathlibExt.Analysis.Calculus.TaylorLittleoRemainderWanted
open scoped Topology

namespace QuadraticGrowthModulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation:max "R[" f ", " p ", " y "]" => (f y - f p - fderiv ℝ f p (y - p))
local notation:max "H[" f ", " p "]" => (fderiv ℝ (fderiv ℝ f) p)

private theorem taylor_bound {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 2 f p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 p, |R[f, p, y] - H[f, p] (y - p) (y - p) / 2| ≤ ε * ‖y - p‖ ^ 2 := by
  filter_upwards [(taylor_isLittleO_multivariable (n := 2) hf).bound he] with y hy
  convert hy using 1 <;> simp [Finset.sum_range_succ, iteratedFDeriv_two_apply,
    iteratedFDeriv_one_apply, Nat.factorial, smul_eq_mul, Real.norm_eq_abs]; ring_nf

private theorem necessary {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 2 f p) {a : ℝ}
    (ha : ∀ᶠ y in 𝓝 p, a * ‖y - p‖ ^ 2 ≤ R[f, p, y]) {u : E} (hu : ‖u‖ = 1) :
    a ≤ H[f, p] u u / 2 := by
  apply le_of_forall_pos_le_add; intro ε he
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (ha.and (taylor_bound hf he))
  let t := r / 2; have ht : 0 < t := half_pos hr
  have hdist : dist (p + t • u) p < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg ht.le, hu, mul_one]
    exact half_lt_self hr
  obtain ⟨hl, hb⟩ := h hdist
  simp only [add_sub_cancel_left, map_smul, smul_apply, smul_eq_mul,
    norm_smul_of_nonneg ht.le, hu, mul_one] at hl hb
  have hU := (abs_le.mp hb).2
  apply (le_of_mul_le_mul_right (a := t ^ 2) _ (sq_pos_of_pos ht))
  linarith only [hl, hU]

private theorem sufficient {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 2 f p) {a b : ℝ} (hab : a < b)
    (hb : ∀ u : E, ‖u‖ = 1 → b ≤ H[f, p] u u / 2) :
    ∀ᶠ y in 𝓝 p, a * ‖y - p‖ ^ 2 ≤ R[f, p, y] := by
  filter_upwards [taylor_bound hf (sub_pos.mpr hab)] with y hy
  let v := y - p
  by_cases hv : v = 0
  · have := sub_eq_zero.mp hv; subst y; simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn.ne']
  have hq := mul_le_mul_of_nonneg_right (hb u hu) (sq_nonneg ‖v‖)
  have he : H[f, p] u u * ‖v‖ ^ 2 = H[f, p] v v := by
    simp [u, smul_eq_mul]; field_simp [hn.ne']
  change |R[f, p, y] - H[f, p] v v / 2| ≤ (b - a) * ‖v‖ ^ 2 at hy
  change a * ‖v‖ ^ 2 ≤ _
  linarith only [(abs_le.mp hy).1, hq, he]

/-- **Local quadratic lower bounds are governed by unit-direction curvatures.**
Let $f:E\to\mathbb R$ be $C^2$ near $p$ in a real normed space, and let $b\in\mathbb R$.
The following are equivalent: (i) for each $a<b$ there is a neighborhood of $p$ on which
$f(y)-f(p)-Df(p)(y-p)\ge a\|y-p\|^2$; (ii) $D^2 f(p)[u,u]\ge 2b$ for every unit vector $u$.
The neighborhood in (i) may depend on $a$; no inequality at $a=b$ is required.

Source: proved here. -/
theorem lower_bounds_iff {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 2 f p) (b : ℝ) :
    (∀ a < b, ∀ᶠ y in 𝓝 p, a * ‖y - p‖ ^ 2 ≤ R[f, p, y]) ↔
      ∀ u : E, ‖u‖ = 1 → b ≤ H[f, p] u u / 2 := by
  refine ⟨fun hall u hu => ?_, fun h a hab => sufficient hf hab h⟩
  by_contra! h; obtain ⟨a, ha, hab⟩ := exists_between h
  exact ha.not_ge (necessary hf (hall a hab) hu)

/-- **The sharp quadratic growth coefficient in finite dimension.**
Let $E$ be a nonzero finite-dimensional real normed space and $f:E\to\mathbb R$ be $C^2$
near $p$. There is a unit vector $u$ minimizing $D^2f(p)[u,u]$ on the unit sphere. Half of
this minimum is the supremum of all real $a$ for which $f(y)-f(p)-Df(p)(y-p)\ge a\|y-p\|^2$
holds throughout some neighborhood of $p$.

Source: proved here. -/
theorem sharp_coefficient [FiniteDimensional ℝ E] [Nontrivial E] {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 2 f p) : ∃ u : E, ‖u‖ = 1 ∧
      (∀ v : E, ‖v‖ = 1 → H[f, p] u u ≤ H[f, p] v v) ∧
      IsLUB {a : ℝ | ∀ᶠ y in 𝓝 p, a * ‖y - p‖ ^ 2 ≤ R[f, p, y]} (H[f, p] u u / 2) := by
  have hc : Continuous (fun v => H[f, p] v v) := H[f, p].continuous.clm_apply continuous_id
  obtain ⟨u, hu, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hmin (v : E) (hv : ‖v‖ = 1) : H[f, p] u u ≤ H[f, p] v v :=
    hm (mem_sphere_zero_iff_norm.mpr hv)
  refine ⟨u, mem_sphere_zero_iff_norm.mp hu, hmin, fun a ha => necessary hf ha
    (mem_sphere_zero_iff_norm.mp hu), ?_⟩
  intro b hb; by_contra! h; obtain ⟨a, hba, ha⟩ := exists_between h
  exact hba.not_ge (hb (sufficient hf ha (fun v hv => by linarith [hmin v hv])))

private theorem positive_two (H : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ)
    (hs : ∀ x y, H x y = H y x) :
    let e : Fin 2 → Fin 2 → ℝ := fun i => Pi.single i 1
    0 < H (e 0) (e 0) → 0 < H (e 0) (e 0) * H (e 1) (e 1) - H (e 0) (e 1) ^ 2 →
      ∀ v ≠ 0, 0 < H v v := by
  intro e ha hdet v hv
  let a := H (e 0) (e 0); let b := H (e 0) (e 1); let c := H (e 1) (e 1)
  have hvv : H v v = a * v 0 ^ 2 + 2 * b * v 0 * v 1 + c * v 1 ^ 2 := by
    have h : v = v 0 • e 0 + v 1 • e 1 := by
      funext i; fin_cases i <;> simp [e]
    conv_lhs => rw [h]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs (e 1) (e 0)]
    dsimp only [a, b, c]; ring
  change 0 < a at ha; change 0 < a * c - b ^ 2 at hdet
  have hid : a * H v v = (a * v 0 + b * v 1) ^ 2 + (a * c - b ^ 2) * v 1 ^ 2 := by rw [hvv]; ring
  have hpos : 0 < a * H v v := by
    rw [hid]; by_cases h : v 1 = 0
    · have h0 : v 0 ≠ 0 := fun h0 => hv (by funext i; fin_cases i <;> assumption)
      simpa only [h, mul_zero, add_zero, ne_eq, zero_pow (by decide : 2 ≠ 0)] using
        sq_pos_of_ne_zero (mul_ne_zero ha.ne' h0)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero h))
  exact pos_of_mul_pos_right hpos ha.le

/-- **The planar Hessian determinant test gives a positive quadratic lower bound.**
Let $f:\mathbb R^2\to\mathbb R$ be $C^2$, let $p$ be a critical point, and let $H$ be its
coordinate Hessian matrix there. If $H_{11}>0$ and $H_{11}H_{22}-H_{12}^2>0$, then $p$ is a
strict local minimum. Moreover $f(y)-f(p)\ge a\|y-p\|_\infty^2$ on some neighborhood of $p$
for some $a>0$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, Exercise
8.6.7, p. 63, asks for the strict minimum at the origin and suggests changing coordinates.
The arbitrary base point and the quadratic bound in the original coordinates are derived here. -/
theorem planar_test {f : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hcrit : fderiv ℝ f p = 0) (ha : 0 < hessianMatrix f p 0 0)
    (hdet : 0 < hessianMatrix f p 0 0 * hessianMatrix f p 1 1 - hessianMatrix f p 0 1 ^ 2) :
    IsStrictLocalMin f p ∧ ∃ a > 0, ∀ᶠ y in 𝓝 p, a * ‖y - p‖ ^ 2 ≤ f y - f p := by
  simp only [hessianMatrix_eq_fderiv_fderiv f hf p] at ha hdet
  have hf' : ContDiffAt ℝ 2 f p := hf.contDiffAt
  have hpos := positive_two H[f, p] (hf'.isSymmSndFDerivAt (by simp)).eq ha hdet
  refine ⟨isStrictLocalMin_of_posDef_secondFDeriv hf.contDiffAt hcrit hpos, ?_⟩
  obtain ⟨u, hu, hm, -⟩ := sharp_coefficient hf'
  have hcurv := hpos u (fun h => by simp [h] at hu)
  refine ⟨H[f, p] u u / 4, by positivity, ?_⟩
  have hb := sufficient hf' (show H[f, p] u u / 4 < H[f, p] u u / 2 by linarith)
    (fun v hv => by linarith [hm v hv])
  simpa [hcrit] using hb

end QuadraticGrowthModulus
