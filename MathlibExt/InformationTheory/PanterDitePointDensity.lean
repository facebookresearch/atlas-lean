/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace InformationTheory

open MeasureTheory Real Filter
open scoped Topology

/-- **Optimal point density for the scalar high-rate distortion functional.**
On a measure space let $p$ be a positive integrable source density of integral one. Suppose
its cube root is integrable, and write $Z$ for its integral. Among positive integrable point
densities $l$ of integral one for which $p/l^2$ is integrable, the least value of
$\int p/l^2$ is $Z^3$. Equality holds precisely for $l=p^{1/3}/Z$ almost everywhere. The
functional is the one used in the high-rate scalar quantization approximation, not the
actual mean squared error of a finite codebook.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1.4, point-density minimization, p. 482. The source uses a real
source with density; the integral minimization here applies to a general measure space.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem panter_dite_point_density {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → ℝ) (hp : ∀ᵐ x ∂μ, 0 < p x) (pn : ∫ x, p x ∂μ = 1)
    (hroot : Integrable (fun x => (p x) ^ (1 / 3 : ℝ)) μ) :
    let r := fun x => (p x) ^ (1 / 3 : ℝ)
    let Z := ∫ x, r x ∂μ
    let u := fun x => r x/Z
    let cost := fun l : X → ℝ => ∫ x, p x/(l x)^2 ∂μ
    0 < Z ∧ Integrable u μ ∧ (∫ x, u x ∂μ) = 1 ∧ cost u = Z^3 ∧
      ∀ l : X → ℝ, (∀ᵐ x ∂μ, 0 < l x) → Integrable l μ → (∫ x, l x ∂μ) = 1 →
        Integrable (fun x => p x/(l x)^2) μ → cost u ≤ cost l ∧ (cost l = cost u ↔ l =ᵐ[μ] u) := by
  intro r Z u cost
  have cube : ∀ᵐ x ∂μ, (r x)^3 = p x := hp.mono fun x hx => by
    dsimp [r]; rw [← rpow_natCast,← rpow_mul hx.le]; norm_num
  have rn : 0 ≤ᵐ[μ] r := hp.mono fun x hx => (rpow_pos_of_pos hx _).le
  have z : 0 < Z := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae rn) ?_; intro e
    have ez := (integral_eq_zero_iff_of_nonneg_ae rn hroot).mp e.symm
    have empty : p =ᵐ[μ] (0 : X → ℝ) := by
      filter_upwards [ez,cube] with x hx h; change r x=0 at hx; simpa [hx] using h.symm
    have tot := integral_congr_ae empty; simp [pn] at tot
  have u0 : ∀ᵐ x ∂μ, 0 < u x := hp.mono fun x hx => div_pos (rpow_pos_of_pos hx _) z
  have ui : Integrable u μ := hroot.div_const _
  have un : (∫ x, u x ∂μ) = 1 := by dsimp only [u]; rw [integral_div]; exact div_self z.ne'
  have pu : ∀ᵐ x ∂μ, p x = Z^3*(u x)^3 := cube.mono fun x hx => by
    rw [← hx]; dsimp only [u]; field_simp
  have vu : (fun x => p x/(u x)^2) =ᵐ[μ] fun x => Z^3*u x := by
    filter_upwards [pu,u0] with x e h; rw [e]; field_simp
  have cu : cost u = Z^3 := by
    dsimp only [cost]; rw [integral_congr_ae vu,integral_const_mul,un,mul_one]
  refine ⟨z,ui,un,cu,?_⟩
  intro l l0 li ln ci
  let gap := fun x => p x/(l x)^2 - 3*Z^3*u x + 2*Z^3*l x
  have gi : Integrable gap μ := (ci.sub (ui.const_mul _)).add (li.const_mul _)
  have factor : ∀ᵐ x ∂μ, gap x = Z^3*(u x-l x)^2*(u x+2*l x)/(l x)^2 := by
    filter_upwards [pu,l0] with x e h; dsimp only [gap]; rw [e]; field_simp; ring
  have gn : 0 ≤ᵐ[μ] gap := by filter_upwards [factor,u0,l0] with x e h k; rw [e]; positivity
  have val : (∫ x, gap x ∂μ) = cost l - cost u := by
    have si : Integrable (fun x => p x/(l x)^2 - (3*Z^3)*u x) μ := ci.sub (ui.const_mul _)
    dsimp only [gap]; rw [integral_add si (li.const_mul (2*Z^3)),
      integral_sub ci (ui.const_mul (3*Z^3)),integral_const_mul,integral_const_mul,ln,un,cu]
    dsimp [cost]; ring
  refine ⟨sub_nonneg.mp (val ▸ integral_nonneg_of_ae gn),?_⟩
  constructor
  · intro e; have h := (integral_eq_zero_iff_of_nonneg_ae gn gi).mp (val.trans (sub_eq_zero.mpr e))
    filter_upwards [h,factor,u0,l0] with x hx ex h1 h2
    change gap x = 0 at hx; rw [ex] at hx
    have ne : u x+2*l x ≠ 0 := by positivity
    have g := (div_eq_zero_iff.mp hx).resolve_right (pow_ne_zero _ h2.ne')
    have hh := (mul_eq_zero.mp ((mul_eq_zero.mp g).resolve_right ne)).resolve_left
      (pow_ne_zero _ z.ne')
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hh)).symm
  · intro e; apply integral_congr_ae; filter_upwards [e] with x hx; rw [hx]

end InformationTheory
