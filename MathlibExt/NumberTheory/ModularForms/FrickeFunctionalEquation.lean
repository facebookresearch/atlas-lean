/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/NumberTheory/ModularForms/LFunction.lean` (Mathlib):
Copyright (c) 2025 David Loeffler. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: David Loeffler
-/

module

public import MathlibExt.NumberTheory.ModularForms.FrickeCuspForm
public import MathlibExt.NumberTheory.ModularForms.MellinCuspForm
public import Mathlib.NumberTheory.ModularForms.LFunction

/-!
# The functional equation of `Λ(f, s)` for weight-two cusp forms on `Γ₀(N)`

For `N ≥ 1` and a cusp form `f ∈ S₂(Γ₀(N))`, let `W_N = !![0, -1; N, 0]` be the Fricke matrix and
`f ∣[2] W_N = CuspForm.fricke N 2 f` the Fricke transform of `f`. The functions
`t ↦ f(it/√N)` and `t ↦ (f ∣[2] W_N)(it/√N)` on `t > 0` satisfy
`f(i/(√N t)) = -t² (f ∣[2] W_N)(it/√N)` and decay faster than any power of `t` as `t → ∞`, so
they form a strong FE-pair of weight `2` and root number `-1` (Mathlib's `WeakFEPair` and
`IsStrongFEPair`). Its `Λ` is the completed `L`-function
`Λ(f, s) = N^{s/2} ∫₀^∞ f(it) t^{s-1} dt = N^{s/2} (2π)^{-s} Γ(s) L(f, s)`, which is therefore
entire and satisfies `Λ(f, 2 - s) = -Λ(f ∣[2] W_N, s)`.

* `CuspForm.completedLFunction N f`: `Λ(f, s)`, the `Λ` of the FE-pair `CuspForm.frickeFEPair`;
* `CuspForm.differentiable_completedLFunction`: `Λ(f, ·)` is entire;
* `CuspForm.completedLFunction_eq_mellin`: `Λ(f, s) = N^{s/2} ∫₀^∞ f(it) t^{s-1} dt` for every
  `s`, and `CuspForm.completedLFunction_eq_cpow_mul_Λ`: `Λ(f, s)` is `N^{s/2}` times Mathlib's
  `ModularForm.Λ`;
* `CuspForm.completedLFunction_eq_LSeries`: for `Re s > 2`,
  `Λ(f, s) = N^{s/2} (2π)^{-s} Γ(s) L(f, s)`;
* `CuspForm.completedLFunction_two_sub`: `Λ(f, 2 - s) = -Λ(f ∣[2] W_N, s)`;
* `CuspForm.completedLFunction_smul`: `Λ(c f, s) = c Λ(f, s)`;
* `CuspForm.sq_eq_one_of_fricke_eq_neg_smul`: if `f ∣[2] W_N = -ε f` and `f ≠ 0`, then
  `ε² = 1`.

Nothing here assumes that `f` is a newform or a Hecke eigenform.

## References

* H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in
  Mathematics 101, American Mathematical Society (2004), author's version, §2.4, pp. 17–18:
  (2.11), `Λ(f, s) := (2π)^{-s} Γ(s) N^{s/2} L(f, s) = N^{s/2} ∫₀^∞ f(it) t^{s-1} dt`, and (2.14),
  `Λ(f, s) = -Λ(w_N(f), 2 - s)`, for a newform `f` of level `N`; Exercises 8 and 9, p. 27.
  Here (2.14) holds with `w_N(f) = f ∣[2] W_N = (Nτ²)⁻¹ f(-1/(Nτ))` (`CuspForm.fricke N 2`, the
  pull-back of `f(τ) dτ` under `τ ↦ -1/(Nτ)`): it is `CuspForm.completedLFunction_two_sub` at
  `2 - s`. Darmon's (2.12), as printed in the author's version, defines
  `w_N(f) = (-1/(Nτ²)) f(-1/(Nτ²))`, with the opposite sign and the argument `-1/(Nτ²)` in place
  of `-1/(Nτ)`; with that sign, (2.14) would read `Λ(f, s) = Λ(f ∣[2] W_N, 2 - s)`.

The asymptotics along the imaginary axis and the construction of `CuspForm.frickeFEPair` follow
Mathlib's `ModularForm.weakFEPair` (`Mathlib/NumberTheory/ModularForms/LFunction.lean`).
-/

@[expose] public section

set_option autoImplicit false

open Complex Set Filter Asymptotics CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm Topology

namespace CuspForm

variable (N : ℕ) [NeZero N]

-- `t ↦ it` tends to the cusp `i∞` as `t → ∞`; a copy of Mathlib's private
-- `ModularForm.tendsto_ofComplex_I_mul_atTop_atImInfty`
-- (`Mathlib/NumberTheory/ModularForms/LFunction.lean`).
private lemma tendsto_ofComplex_I_mul_atTop :
    Tendsto (fun t : ℝ ↦ ofComplex (I * t)) atTop atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [ofComplex_apply_of_im_pos, ht, ← coe_im]

omit [NeZero N] in
-- For `a > 0`, `t ↦ h(iat)` decays faster than any power of `t` as `t → ∞`; adapted from the
-- proof of Mathlib's private `ModularForm.isBigO_comp_ofComplex_I_mul_sub_valueAtInfty`
-- (`Mathlib/NumberTheory/ModularForms/LFunction.lean`).
private lemma isBigO_comp_ofComplex_I_mul_rpow {k : ℤ} (h : CuspForm (Gamma0 N) k) {a : ℝ}
    (ha : 0 < a) (r : ℝ) :
    (fun t : ℝ ↦ h (ofComplex (I * ((a * t : ℝ) : ℂ)))) =O[atTop] (fun t : ℝ ↦ t ^ r) := by
  have hmem : (1 : ℝ) ∈
      ((Gamma0 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  have hdec := CuspFormClass.exp_decay_atImInfty h one_pos hmem
  have htend : Tendsto (fun t : ℝ ↦ ofComplex (I * ((a * t : ℝ) : ℂ))) atTop atImInfty :=
    tendsto_ofComplex_I_mul_atTop.comp (tendsto_id.const_mul_atTop ha)
  refine (hdec.comp_tendsto htend).trans ?_
  have hb : 0 < 2 * π * a := by positivity
  refine (EventuallyEq.isBigO ?_).trans (isLittleO_exp_neg_mul_rpow_atTop hb r).isBigO
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hat : 0 < a * t := mul_pos ha ht
  simp only [Function.comp_apply]
  rw [ofComplex_apply_of_im_pos (by simpa using hat)]
  simp [← coe_im]
  ring_nf

omit [NeZero N] in
-- For `a > 0`, `t ↦ h(iat)` is continuous on `t > 0`.
private lemma continuousOn_comp_ofComplex_I_mul {k : ℤ} (h : CuspForm (Gamma0 N) k) {a : ℝ}
    (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ h (ofComplex (I * ((a * t : ℝ) : ℂ)))) (Ioi 0) := by
  have hd := (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo h)).continuousOn
  refine hd.comp (by fun_prop) fun t (ht : 0 < t) ↦ ?_
  simpa using mul_pos ha ht

-- The scaling factor `(√N)⁻¹` of the Fricke pair is positive.
private lemma inv_sqrt_pos : 0 < (√(N : ℝ))⁻¹ := by
  have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  positivity

-- The Fricke relation on the imaginary axis: `h(i/(√N x)) = -x² (h ∣[2] W_N)(ix/√N)`.
private lemma fricke_relation (h : CuspForm (Gamma0 N) 2) {x : ℝ} (hx : 0 < x) :
    h (ofComplex (I * (((√(N : ℝ))⁻¹ * (1 / x) : ℝ) : ℂ))) =
      (-1 * ((x ^ (2 : ℝ) : ℝ) : ℂ)) *
        fricke N 2 h (ofComplex (I * (((√(N : ℝ))⁻¹ * x : ℝ) : ℂ))) := by
  set a : ℝ := (√(N : ℝ))⁻¹ with ha_def
  have ha : 0 < a := inv_sqrt_pos N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNa : (N : ℝ) * a ^ 2 = 1 := by
    rw [ha_def, inv_pow, Real.sq_sqrt hNpos.le, mul_inv_cancel₀ hNpos.ne']
  have him : 0 < (I * ((a * x : ℝ) : ℂ)).im := by simpa using mul_pos ha hx
  have him' : 0 < (I * ((a * (1 / x) : ℝ) : ℂ)).im := by
    simpa using mul_pos ha (one_div_pos.mpr hx)
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hNa' : (N : ℂ) * (a : ℂ) ^ 2 = 1 := by exact_mod_cast hNa
  rw [ofComplex_apply_of_im_pos him, ofComplex_apply_of_im_pos him', fricke_apply_two]
  have hW : frickeGL N • (⟨I * ((a * x : ℝ) : ℂ), him⟩ : ℍ) =
      ⟨I * ((a * (1 / x) : ℝ) : ℂ), him'⟩ := by
    ext
    rw [coe_frickeGL_smul, coe_mk, coe_mk]
    push_cast
    rw [div_eq_iff (by simp [hN, hx0, ha0, I_ne_zero])]
    field_simp
    linear_combination (-(a : ℂ) ^ 2 * N) * I_sq + hNa'
  rw [hW, coe_mk]
  set c := h ⟨I * ((a * (1 / x) : ℝ) : ℂ), him'⟩ with hc
  rw [Real.rpow_two]
  push_cast
  rw [zpow_neg, zpow_two]
  field_simp
  linear_combination (c * a ^ 2 * N) * I_sq - c * hNa'

-- Built field by field like Mathlib's `ModularForm.weakFEPair`
-- (`Mathlib/NumberTheory/ModularForms/LFunction.lean`).
/-- **The Fricke FE-pair** of a weight-two cusp form `f` on `Γ₀(N)`, `N ≥ 1`: the functions
`t ↦ f(it/√N)` and `t ↦ (f ∣[2] W_N)(it/√N)` on `t > 0`, with `W_N = !![0, -1; N, 0]`
(`CuspForm.fricke N 2 f`), as a Mathlib `WeakFEPair` of weight `2`, root number `-1` and constant
terms `0`; its functional equation is `f(i/(√N t)) = -t² (f ∣[2] W_N)(it/√N)`. -/
noncomputable def frickeFEPair (f : CuspForm (Gamma0 N) 2) : WeakFEPair ℂ where
  f t := f (ofComplex (I * (((√(N : ℝ))⁻¹ * t : ℝ) : ℂ)))
  g t := fricke N 2 f (ofComplex (I * (((√(N : ℝ))⁻¹ * t : ℝ) : ℂ)))
  k := 2
  ε := -1
  f₀ := 0
  g₀ := 0
  -- `by exact` keeps the private lemmas out of the exposed definition
  hf_int := by
    exact (continuousOn_comp_ofComplex_I_mul N f (inv_sqrt_pos N)).locallyIntegrableOn
      measurableSet_Ioi
  hg_int := by
    exact (continuousOn_comp_ofComplex_I_mul N (fricke N 2 f)
      (inv_sqrt_pos N)).locallyIntegrableOn measurableSet_Ioi
  hk := two_pos
  hε := by norm_num
  h_feq x hx := by
    rw [smul_eq_mul]
    exact fricke_relation N f hx
  hf_top r := by
    simpa using isBigO_comp_ofComplex_I_mul_rpow N f (inv_sqrt_pos N) r
  hg_top r := by
    simpa using isBigO_comp_ofComplex_I_mul_rpow N (fricke N 2 f) (inv_sqrt_pos N) r

/-- For `N ≥ 1` and a weight-two cusp form `f` on `Γ₀(N)`, the Fricke FE-pair
`CuspForm.frickeFEPair N f` is a strong FE-pair: both of its constant terms are `0`. -/
theorem isStrongFEPair_frickeFEPair (f : CuspForm (Gamma0 N) 2) :
    IsStrongFEPair (frickeFEPair N f) :=
  ⟨rfl, rfl⟩

/-- **The completed `L`-function** `Λ(f, s)` of a weight-two cusp form `f` on `Γ₀(N)`, `N ≥ 1`:
the `Λ` of the Fricke FE-pair `CuspForm.frickeFEPair N f`. It is
`N^{s/2} ∫₀^∞ f(it) t^{s-1} dt` for every `s` (`CuspForm.completedLFunction_eq_mellin`) and
`N^{s/2} (2π)^{-s} Γ(s) L(f, s)` for `Re s > 2` (`CuspForm.completedLFunction_eq_LSeries`). -/
noncomputable def completedLFunction (f : CuspForm (Gamma0 N) 2) : ℂ → ℂ :=
  (frickeFEPair N f).Λ

/-- For `N ≥ 1` and a weight-two cusp form `f` on `Γ₀(N)`, the completed `L`-function `Λ(f, ·)`
(`CuspForm.completedLFunction N f`) is entire. -/
theorem differentiable_completedLFunction (f : CuspForm (Gamma0 N) 2) :
    Differentiable ℂ (completedLFunction N f) :=
  (isStrongFEPair_frickeFEPair N f).differentiable_Λ

-- `((√N)⁻¹)^{-s} = N^{s/2}`.
private lemma inv_sqrt_cpow_neg (s : ℂ) :
    (((√(N : ℝ))⁻¹ : ℝ) : ℂ) ^ (-s) = (N : ℂ) ^ (s / 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : (((√(N : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_sqrt_pos N).ne'
  have h2 : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [cpow_def_of_ne_zero h1, cpow_def_of_ne_zero h2, ← ofReal_log (inv_sqrt_pos N).le,
    Real.log_inv, Real.log_sqrt hNpos.le, ← ofReal_natCast, ← ofReal_log hNpos.le]
  congr 1
  push_cast
  ring

/-- **The integral representation of `Λ(f, s)`.** For `N ≥ 1`, a weight-two cusp form `f` on
`Γ₀(N)` and every `s ∈ ℂ`, `Λ(f, s) = N^{s/2} ∫₀^∞ f(it) t^{s-1} dt`, the integral being the Mellin
transform `mellin (fun t ↦ f(it)) s`. -/
theorem completedLFunction_eq_mellin (f : CuspForm (Gamma0 N) 2) (s : ℂ) :
    completedLFunction N f s =
      (N : ℂ) ^ (s / 2) * mellin (fun t : ℝ ↦ f (ofComplex (I * t))) s := by
  rw [completedLFunction, (isStrongFEPair_frickeFEPair N f).Λ_eq]
  rw [show (frickeFEPair N f).f =
      fun t : ℝ ↦ (fun u : ℝ ↦ f (ofComplex (I * (u : ℂ)))) ((√(N : ℝ))⁻¹ * t) from rfl,
    mellin_comp_mul_left (fun u : ℝ ↦ f (ofComplex (I * (u : ℂ)))) s (inv_sqrt_pos N),
    inv_sqrt_cpow_neg, smul_eq_mul]

/-- For `N ≥ 1`, a weight-two cusp form `f` on `Γ₀(N)` and every `s ∈ ℂ`, `Λ(f, s)` is `N^{s/2}`
times Mathlib's completed `L`-function `ModularForm.Λ` of `f`. -/
theorem completedLFunction_eq_cpow_mul_Λ (f : CuspForm (Gamma0 N) 2) (s : ℂ) :
    completedLFunction N f s =
      (N : ℂ) ^ (s / 2) * ModularForm.Λ (by norm_num : (0 : ℤ) < 2) f s := by
  rw [completedLFunction_eq_mellin, CuspForm.Λ_eq_mellin]

/-- **The Dirichlet series of `Λ(f, s)`.** For `N ≥ 1`, a weight-two cusp form `f` on `Γ₀(N)` and
`Re s > 2`, `Λ(f, s) = N^{s/2} (2π)^{-s} Γ(s) L(f, s)`, where `L(f, s) = ∑ aₙ n^{-s}` and `aₙ` is
the `n`-th coefficient of the `q`-expansion of `f` of width `1`. -/
theorem completedLFunction_eq_LSeries (f : CuspForm (Gamma0 N) 2) {s : ℂ} (hs : 2 < s.re) :
    completedLFunction N f s = (N : ℂ) ^ (s / 2) * (2 * π) ^ (-s) * Gamma s *
      LSeries (fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s := by
  have hcoeff := CuspFormClass.qExpansion_isBigO f
  rw [strictWidthInfty_Gamma0] at hcoeff
  have hsum : Summable fun n : ℕ ↦
      ‖(UpperHalfPlane.qExpansion 1 f).coeff n‖ / (n : ℝ) ^ s.re := by
    apply summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by linarith : 1 - s.re < -1))
    have h2 : (fun n : ℕ ↦ ‖(UpperHalfPlane.qExpansion 1 f).coeff n‖ / (n : ℝ) ^ s.re)
        =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ s.re)⁻¹ := by
      simp only [div_eq_mul_inv]
      exact IsBigO.mul (by simpa using hcoeff.norm_left) (isBigO_refl _ _)
    refine h2.congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← Real.rpow_neg (Nat.cast_nonneg n), ← Real.rpow_add (by exact_mod_cast hn)]
    ring_nf
  obtain ⟨-, heq⟩ := completedLSeries_Gamma0_two_eq_mellin N f (by linarith) hsum
  rw [completedLFunction_eq_mellin, ← heq]
  ring

/-- **The functional equation of `Λ(f, s)`.** For `N ≥ 1`, a weight-two cusp form `f` on `Γ₀(N)`
and every `s ∈ ℂ`, `Λ(f, 2 - s) = -Λ(f ∣[2] W_N, s)`, where `f ∣[2] W_N = CuspForm.fricke N 2 f`,
`(f ∣[2] W_N)(τ) = (Nτ²)⁻¹ f(-1/(Nτ))`. -/
theorem completedLFunction_two_sub (f : CuspForm (Gamma0 N) 2) (s : ℂ) :
    completedLFunction N f (2 - s) = -completedLFunction N (fricke N 2 f) s := by
  have hfe := (frickeFEPair N f).functional_equation s
  have hk : ((frickeFEPair N f).k : ℂ) = 2 := by norm_num [frickeFEPair]
  rw [hk] at hfe
  rw [completedLFunction, hfe, (isStrongFEPair_frickeFEPair N f).symm.Λ_eq, completedLFunction,
    (isStrongFEPair_frickeFEPair N (fricke N 2 f)).Λ_eq]
  rw [show (frickeFEPair N f).ε = -1 from rfl, neg_one_smul]
  rfl

/-- For `N ≥ 1`, a weight-two cusp form `f` on `Γ₀(N)`, `c ∈ ℂ` and every `s ∈ ℂ`,
`Λ(c f, s) = c Λ(f, s)`. -/
theorem completedLFunction_smul (c : ℂ) (f : CuspForm (Gamma0 N) 2) (s : ℂ) :
    completedLFunction N (c • f) s = c * completedLFunction N f s := by
  rw [completedLFunction, completedLFunction, (isStrongFEPair_frickeFEPair N _).Λ_eq,
    (isStrongFEPair_frickeFEPair N f).Λ_eq, ← smul_eq_mul, ← mellin_const_smul]
  rfl

/-- **The Fricke eigenvalue is a sign.** For `N ≥ 1` and a nonzero weight-two cusp form `f` on
`Γ₀(N)` with `f ∣[2] W_N = -ε f` (`CuspForm.fricke N 2 f = -ε • f`), `ε² = 1`. -/
theorem sq_eq_one_of_fricke_eq_neg_smul (f : CuspForm (Gamma0 N) 2) {ε : ℂ}
    (hf : fricke N 2 f = -ε • f) (h0 : f ≠ 0) : ε ^ 2 = 1 := by
  have h := fricke_fricke_two N f
  rw [hf, map_smul, hf, smul_smul] at h
  have h' : (ε ^ 2 - 1) • f = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero, ← h]
    congr 1
    ring
  rcases smul_eq_zero.mp h' with h'' | h''
  · exact sub_eq_zero.mp h''
  · exact absurd h'' h0

end CuspForm
