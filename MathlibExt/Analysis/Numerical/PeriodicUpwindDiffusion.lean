/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import MathlibExt.Analysis.Numerical.Certified

/-!
# Periodic upwind–diffusion on a nodal grid

The three-point explicit stencil uses one-sided upwinding for nonnegative advection and a centered
second difference for diffusion. Its coefficients sum to one for all Courant and diffusion numbers,
and are nonnegative when `ν ≥ 0`, `μ ≥ 0` and `ν + 2 * μ ≤ 1`. The grid wraps through `ZMod N`,
so the two shifts are permutations and the update preserves the sum of the nodal values.

The positive-coefficient criterion is discussed in L. R. Hellevik, *Numerical Methods for
Engineers*, §7.3, equations (7.18)–(7.21). For the upwind part, see *Numerical Methods I*,
University of Münster, chapter 2, §2.2.
-/

public section

open Finset Set

namespace MathlibExt.Analysis.Numerical

/-- One explicit periodic upwind–diffusion step sends `v` to the function
`j ↦ (1 - ν - 2 * μ) * v j + (ν + μ) * v (j - 1) + μ * v (j + 1)`.
The parameters `ν` and `μ` are the Courant and diffusion numbers, and `j - 1` and `j + 1`
are taken modulo the number `N` of grid nodes. -/
@[expose] noncomputable def periodicUpwindDiffusionStep {N : ℕ} (ν μ : ℝ) (v : ZMod N → ℝ)
    (j : ZMod N) : ℝ :=
  (1 - ν - 2 * μ) * v j + (ν + μ) * v (j - 1) + μ * v (j + 1)

/-- Let `ν ≥ 0` and `μ ≥ 0` satisfy the CFL condition `ν + 2 * μ ≤ 1`. Then a periodic
upwind–diffusion step preserves any pointwise interval containing the old nodal values. -/
lemma periodicUpwindDiffusionStep_mem_Icc {N : ℕ} {ν μ lo hi : ℝ}
    (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hcfl : ν + 2 * μ ≤ 1) {v : ZMod N → ℝ}
    (hv : ∀ j, v j ∈ Icc lo hi) (j : ZMod N) :
    periodicUpwindDiffusionStep ν μ v j ∈ Icc lo hi := by
  have h0 : 0 ≤ 1 - ν - 2 * μ := by linarith
  have h1 : 0 ≤ ν + μ := add_nonneg hν hμ
  have hsum (x : ℝ) : (1 - ν - 2 * μ) * x + (ν + μ) * x + μ * x = x := by ring
  constructor
  · rw [← hsum lo]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hv j).1 h0)
      (mul_le_mul_of_nonneg_left (hv (j - 1)).1 h1))
      (mul_le_mul_of_nonneg_left (hv (j + 1)).1 hμ)
  · rw [← hsum hi]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hv j).2 h0)
      (mul_le_mul_of_nonneg_left (hv (j - 1)).2 h1))
      (mul_le_mul_of_nonneg_left (hv (j + 1)).2 hμ)

/-- The periodic upwind–diffusion step conserves the sum of the nodal values for every choice of
Courant and diffusion numbers, without a CFL assumption. -/
lemma sum_periodicUpwindDiffusionStep {N : ℕ} [NeZero N] (ν μ : ℝ) (v : ZMod N → ℝ) :
    ∑ j, periodicUpwindDiffusionStep ν μ v j = ∑ j, v j := by
  have hleft : (∑ j, v (j - 1)) = ∑ j, v j := by
    calc
      _ = ∑ j, v (Equiv.addRight (-1 : ZMod N) j) := by
        apply Finset.sum_congr rfl
        intro j _
        change v (j - 1) = v (j + -1)
        rw [sub_eq_add_neg]
      _ = _ := Equiv.sum_comp (Equiv.addRight (-1 : ZMod N)) v
  have hright : (∑ j, v (j + 1)) = ∑ j, v j :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) v
  simp only [periodicUpwindDiffusionStep, sum_add_distrib, ← mul_sum, hleft, hright]
  ring

/-- Let `ν ≥ 0` and `μ ≥ 0` satisfy `ν + 2 * μ ≤ 1` on a finite periodic grid. Then the
upwind–diffusion step does not increase the maximum absolute difference of two nodal states. -/
lemma norm_periodicUpwindDiffusionStep_sub_le {N : ℕ} [NeZero N] {ν μ : ℝ}
    (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hcfl : ν + 2 * μ ≤ 1) (v w : ZMod N → ℝ) :
    ‖periodicUpwindDiffusionStep ν μ v - periodicUpwindDiffusionStep ν μ w‖ ≤ ‖v - w‖ := by
  have hb (j : ZMod N) : (v - w) j ∈ Icc (-‖v - w‖) ‖v - w‖ := by
    have hj := (pi_norm_le_iff_of_nonneg (norm_nonneg (v - w))).1 le_rfl j
    rw [Real.norm_eq_abs] at hj
    exact abs_le.1 hj
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (v - w))).2 fun j => ?_
  have heq : (periodicUpwindDiffusionStep ν μ v - periodicUpwindDiffusionStep ν μ w) j =
      periodicUpwindDiffusionStep ν μ (v - w) j := by
    simp only [periodicUpwindDiffusionStep, Pi.sub_apply]
    ring
  rw [heq, Real.norm_eq_abs, abs_le]
  exact periodicUpwindDiffusionStep_mem_Icc hν hμ hcfl hb j

private lemma abs_time_taylor_le {f : ℝ → ℝ} {T t dt B : ℝ} (hT : 0 < T)
    (hdt : 0 < dt) (hf : ContDiffOn ℝ 2 f (Icc 0 T))
    (ht : t ∈ Icc 0 T) (he : t + dt ∈ Icc 0 T)
    (hB : ∀ s ∈ Icc 0 T, |iteratedDerivWithin 2 f (Icc 0 T) s| ≤ B) :
    |f (t + dt) - (f t + derivWithin f (Icc 0 T) t * dt)| ≤ B / 2 * dt ^ 2 := by
  have hne : t ≠ t + dt := by linarith
  have hs : uIcc t (t + dt) ⊆ Icc 0 T := uIcc_subset_Icc ht he
  have hd := derivWithin_subset hs ((uniqueDiffOn_uIcc hne) t left_mem_uIcc)
    (hf.differentiableOn (by norm_num) t ht)
  have hbound (y : ℝ) (hy : y ∈ uIoo t (t + dt)) : |iteratedDeriv 2 f y| ≤ B := by
    have hy' : y ∈ Icc 0 T := hs (Ioo_subset_Icc_self hy)
    have hlocal := hf.contDiffAt (Filter.mem_of_superset (Icc_mem_nhds_iff.2 hy) hs)
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) hlocal hy']
    exact hB y hy'
  have hp : taylorWithinEval f 1 (uIcc t (t + dt)) t (t + dt) =
      f t + derivWithin f (Icc 0 T) t * dt := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_one, hd]
    simp [smul_eq_mul, mul_comm]
  have hb := Certified.abs_sub_taylorWithinEval_le (n := 1) (hf.mono hs) hbound
  rw [hp, show (1 + 1 : ℕ) = 2 from rfl, Nat.factorial_two, add_sub_cancel_left, sq_abs] at hb
  linarith

private lemma abs_backward_taylor_le {f : ℝ → ℝ} {x dx B : ℝ}
    (hf : ContDiff ℝ 2 f) (hB : ∀ y, |iteratedDeriv 2 f y| ≤ B) :
    |f (x - dx) - f x + dx * deriv f x| ≤ B / 2 * dx ^ 2 := by
  have h := Certified.abs_sub_taylor_sum_le (n := 1) (x₀ := x) (x := x - dx) hf
    (fun y _ => hB y)
  have hd : x - dx - x = -dx := by ring
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, hd, sq_abs, neg_sq] at h
  rw [show f (x - dx) - f x + dx * deriv f x =
    f (x - dx) - (f x + -(deriv f x * dx)) by ring]
  simpa only [div_mul_eq_mul_div] using h

private lemma cubicTaylor_le {f : ℝ → ℝ} {x d B : ℝ}
    (hf : ContDiff ℝ 4 f) (hB : ∀ y, |iteratedDeriv 4 f y| ≤ B) :
    |f (x + d) - (f x + deriv f x * d + iteratedDeriv 2 f x * d ^ 2 / 2 +
      iteratedDeriv 3 f x * d ^ 3 / 6)| ≤ B * d ^ 4 / 24 := by
  have h := Certified.abs_sub_taylor_sum_le (n := 3) (x₀ := x) (x := x + d) hf
    (fun y _ => hB y)
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, add_sub_cancel_left] at h
  have hpow : |d| ^ 4 = d ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [hpow] at h
  convert h using 1
  congr 1
  ring

private lemma abs_centered_second_taylor_le {f : ℝ → ℝ} {x dx B : ℝ}
    (hf : ContDiff ℝ 4 f) (hB : ∀ y, |iteratedDeriv 4 f y| ≤ B) :
    |f (x - dx) - 2 * f x + f (x + dx) - dx ^ 2 * iteratedDeriv 2 f x| ≤
      B / 12 * dx ^ 4 := by
  have hl := cubicTaylor_le (x := x) (d := -dx) hf hB
  have hr := cubicTaylor_le (x := x) (d := dx) hf hB
  rw [← sub_eq_add_neg x dx] at hl
  norm_num [neg_pow] at hl
  rw [abs_le] at hl hr ⊢
  constructor <;> nlinarith only [hl.1, hl.2, hr.1, hr.2]

private lemma periodic_grid_succ {N : ℕ} [NeZero N] (hN : 2 ≤ N) {f : ℝ → ℝ}
    {ℓ dx : ℝ} (hℓ : (N : ℝ) * dx = ℓ) (hf : Function.Periodic f ℓ) (j : ZMod N) :
    f (((j + 1).val : ℝ) * dx) = f ((j.val : ℝ) * dx + dx) := by
  let _ : Fact (1 < N) := ⟨by omega⟩
  have hv := ZMod.val_lt j
  rw [ZMod.val_add, ZMod.val_one]
  by_cases hj : j.val + 1 < N
  · rw [Nat.mod_eq_of_lt hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  · have he : j.val + 1 = N := by omega
    have hc : (j.val : ℝ) + 1 = N := by exact_mod_cast he
    have hx : (j.val : ℝ) * dx + dx = ℓ := by
      calc
        _ = ((j.val : ℝ) + 1) * dx := by ring
        _ = ℓ := by rw [hc, hℓ]
    rw [he, Nat.mod_self, Nat.cast_zero, zero_mul, hx]
    simpa using (hf 0).symm

private lemma periodic_grid_pred {N : ℕ} [NeZero N] (hN : 2 ≤ N) {f : ℝ → ℝ}
    {ℓ dx : ℝ} (hℓ : (N : ℝ) * dx = ℓ) (hf : Function.Periodic f ℓ) (j : ZMod N) :
    f (((j - 1).val : ℝ) * dx) = f ((j.val : ℝ) * dx - dx) := by
  have hg : Function.Periodic (fun x => f (x - dx)) ℓ := by
    intro x
    change f (x + ℓ - dx) = f (x - dx)
    rw [show x + ℓ - dx = x - dx + ℓ by ring]
    exact hf _
  have h := periodic_grid_succ hN hℓ hg (j - 1)
  rw [sub_add_cancel] at h
  simpa only [add_sub_cancel_right] using h.symm

private lemma abs_stencil_defect_le {c l r y Ut Ux Uxx a D dt dx ν μ Btt Bxx B4 : ℝ}
    (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hνdx : ν * dx = a * dt) (hμdx : μ * dx ^ 2 = D * dt)
    (hpde : Ut + a * Ux = D * Uxx)
    (ht : |y - (c + Ut * dt)| ≤ Btt / 2 * dt ^ 2)
    (hl : |l - c + dx * Ux| ≤ Bxx / 2 * dx ^ 2)
    (hs : |l - 2 * c + r - dx ^ 2 * Uxx| ≤ B4 / 12 * dx ^ 4) :
    |y - ((1 - ν - 2 * μ) * c + (ν + μ) * l + μ * r)| ≤
      dt * ((dt * Btt + a * dx * Bxx + D * dx ^ 2 * B4 / 6) / 2) := by
  have he : y - ((1 - ν - 2 * μ) * c + (ν + μ) * l + μ * r) =
      (y - (c + Ut * dt)) - ν * (l - c + dx * Ux) -
        μ * (l - 2 * c + r - dx ^ 2 * Uxx) := by
    linear_combination dt * hpde + Ux * hνdx - Uxx * hμdx
  rw [he, ← Real.norm_eq_abs]
  rw [← Real.norm_eq_abs] at ht hl hs
  calc
    _ ≤ ‖y - (c + Ut * dt)‖ + ‖ν * (l - c + dx * Ux)‖ +
        ‖μ * (l - 2 * c + r - dx ^ 2 * Uxx)‖ :=
      (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)
    _ ≤ Btt / 2 * dt ^ 2 + ν * (Bxx / 2 * dx ^ 2) + μ * (B4 / 12 * dx ^ 4) := by
      rw [norm_mul, norm_mul, Real.norm_eq_abs ν, Real.norm_eq_abs μ,
        abs_of_nonneg hν, abs_of_nonneg hμ]
      exact add_le_add (add_le_add ht (mul_le_mul_of_nonneg_left hl hν))
        (mul_le_mul_of_nonneg_left hs hμ)
    _ = _ := by
      linear_combination (Bxx * dx / 2) * hνdx + (B4 * dx ^ 2 / 12) * hμdx

/-- **Periodic upwind–diffusion scheme.** Let `ℓ, T, dx, dt > 0` and `N ≥ 2` with `N * dx = ℓ`.
For advection speed `a ≥ 0` and diffusivity `D ≥ 0`, take Courant number `ν = a * dt / dx` and
diffusion number `μ = D * dt / dx ^ 2`. Assume the CFL condition `ν + 2 * μ ≤ 1` throughout.
Then the step preserves nonnegative data, every interval containing the nodal values, and their sum.

Let `u x t` solve `uₜ + a uₓ = D uₓₓ` on the periodic cylinder up to time `T`. The time traces
are `C²` on `[0, T]`, the ℓ-periodic spatial lifts are `C⁴`, and throughout `[0, T]` they satisfy
`|uₜₜ| ≤ Btt`, `|uₓₓ| ≤ Bxx` and `|uₓₓₓₓ| ≤ B4`, with time derivatives taken within the
closed time interval. The sample at node `j` and step `n` is `u (j.val * dx) (n * dt)`, not a
cell average. For every step with `(n + 1) * dt ≤ T`, the one-step defect of the exact samples
is at most `dt * C`. Under the same CFL condition, if the initial maximum nodal error is at
most `ε₀` and the numerical states follow the scheme, then their maximum nodal error at every
step with `n * dt ≤ T` is at most `ε₀ + T * C`, where
`C = (dt * Btt + a * dx * Bxx + D * dx ^ 2 * B4 / 6) / 2`. -/
lemma periodic_upwind_diffusion_scheme {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {ℓ T dx dt a D Btt Bxx B4 ε₀ : ℝ} (hgrid : (N : ℝ) * dx = ℓ)
    (hT : 0 < T) (hdx : 0 < dx) (hdt : 0 < dt) (ha : 0 ≤ a) (hD : 0 ≤ D)
    {u : ℝ → ℝ → ℝ} {v : ℕ → ZMod N → ℝ}
    (hperiod : ∀ t ∈ Icc 0 T, Function.Periodic (fun x => u x t) ℓ)
    (htime : ∀ x, ContDiffOn ℝ 2 (u x) (Icc 0 T))
    (hspace : ∀ t ∈ Icc 0 T, ContDiff ℝ 4 (fun x => u x t))
    (hpde : ∀ x t, t ∈ Icc 0 T → derivWithin (u x) (Icc 0 T) t +
      a * deriv (fun y => u y t) x = D * iteratedDeriv 2 (fun y => u y t) x)
    (htt : ∀ x t, t ∈ Icc 0 T → |iteratedDerivWithin 2 (u x) (Icc 0 T) t| ≤ Btt)
    (hxx : ∀ x t, t ∈ Icc 0 T → |iteratedDeriv 2 (fun y => u y t) x| ≤ Bxx)
    (hx4 : ∀ x t, t ∈ Icc 0 T → |iteratedDeriv 4 (fun y => u y t) x| ≤ B4) :
    let ν := a * dt / dx
    let μ := D * dt / dx ^ 2
    let t (n : ℕ) := (n : ℝ) * dt
    let w (n : ℕ) (j : ZMod N) := u ((j.val : ℝ) * dx) (t n)
    let E (n : ℕ) := ‖v n - w n‖
    let C := (dt * Btt + a * dx * Bxx + D * dx ^ 2 * B4 / 6) / 2
    ν + 2 * μ ≤ 1 →
    (∀ n, t (n + 1) ≤ T → v (n + 1) = periodicUpwindDiffusionStep ν μ (v n)) →
    E 0 ≤ ε₀ →
    (∀ z : ZMod N → ℝ, (∀ j, 0 ≤ z j) → ∀ j, 0 ≤ periodicUpwindDiffusionStep ν μ z j) ∧
    (∀ lo hi (z : ZMod N → ℝ), (∀ j, z j ∈ Set.Icc lo hi) →
      ∀ j, periodicUpwindDiffusionStep ν μ z j ∈ Set.Icc lo hi) ∧
    (∀ z : ZMod N → ℝ, ∑ j, periodicUpwindDiffusionStep ν μ z j = ∑ j, z j) ∧
    (∀ n, t (n + 1) ≤ T →
      ‖w (n + 1) - periodicUpwindDiffusionStep ν μ (w n)‖ ≤ dt * C) ∧
    (∀ n, t n ≤ T → E n ≤ ε₀ + T * C) := by
  intro ν μ t w E C hcfl hstep hinit
  have hν : 0 ≤ ν := div_nonneg (mul_nonneg ha hdt.le) hdx.le
  have hμ : 0 ≤ μ := div_nonneg (mul_nonneg hD hdt.le) (sq_nonneg dx)
  have hνdx : ν * dx = a * dt := div_mul_cancel₀ _ hdx.ne'
  have hμdx : μ * dx ^ 2 = D * dt := div_mul_cancel₀ _ (pow_ne_zero _ hdx.ne')
  have hts (n : ℕ) : t (n + 1) = t n + dt := by simp [t, Nat.cast_add, add_mul]
  have ht (n : ℕ) (hn : t n ≤ T) : t n ∈ Icc 0 T := ⟨by dsimp [t]; positivity, hn⟩
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hBtt : 0 ≤ Btt := (abs_nonneg _).trans (htt 0 0 ht0)
  have hBxx : 0 ≤ Bxx := (abs_nonneg _).trans (hxx 0 0 ht0)
  have hB4 : 0 ≤ B4 := (abs_nonneg _).trans (hx4 0 0 ht0)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hprev (n : ℕ) (hn : t (n + 1) ≤ T) : t n ≤ T := by rw [hts] at hn; linarith
  have hlocal (n : ℕ) (hn : t (n + 1) ≤ T) :
      ‖w (n + 1) - periodicUpwindDiffusionStep ν μ (w n)‖ ≤ dt * C := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hdt.le hC)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    let x := (j.val : ℝ) * dx
    let f : ℝ → ℝ := fun y => u y (t n)
    have htn := ht n (hprev n hn)
    have hte : t n + dt ∈ Icc 0 T := by rw [← hts]; exact ht (n + 1) hn
    change |u x (t (n + 1)) - ((1 - ν - 2 * μ) * f x +
      (ν + μ) * f (((j - 1).val : ℝ) * dx) + μ * f (((j + 1).val : ℝ) * dx))| ≤ dt * C
    rw [hts, periodic_grid_pred (f := f) hN hgrid (hperiod (t n) htn) j,
      periodic_grid_succ (f := f) hN hgrid (hperiod (t n) htn) j]
    have hf := hspace (t n) htn
    have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
    exact abs_stencil_defect_le hν hμ hνdx hμdx (hpde x (t n) htn)
      (abs_time_taylor_le hT hdt (htime x) htn hte (htt x))
      (abs_backward_taylor_le hf₂ (fun y => hxx y (t n) htn))
      (abs_centered_second_taylor_le hf (fun y => hx4 y (t n) htn))
  have hprop (n : ℕ) (hn : t (n + 1) ≤ T) : E (n + 1) ≤ E n + dt * C := by
    change ‖v (n + 1) - w (n + 1)‖ ≤ ‖v n - w n‖ + dt * C
    rw [hstep n hn]
    calc
      _ ≤ ‖periodicUpwindDiffusionStep ν μ (v n) - periodicUpwindDiffusionStep ν μ (w n)‖ +
          ‖periodicUpwindDiffusionStep ν μ (w n) - w (n + 1)‖ := by
        rw [← sub_add_sub_cancel (periodicUpwindDiffusionStep ν μ (v n))
          (periodicUpwindDiffusionStep ν μ (w n)) (w (n + 1))]
        exact norm_add_le _ _
      _ ≤ _ := add_le_add (norm_periodicUpwindDiffusionStep_sub_le hν hμ hcfl _ _)
        ((norm_sub_rev _ _).trans_le (hlocal n hn))
  have hg (n : ℕ) (hn : t n ≤ T) : E n ≤ ε₀ + t n * C := by
    induction n with
    | zero => simpa [t] using hinit
    | succ n ih =>
      calc
        E (n + 1) ≤ E n + dt * C := hprop n hn
        _ ≤ ε₀ + t n * C + dt * C := add_le_add (ih (hprev n hn)) le_rfl
        _ = ε₀ + t (n + 1) * C := by rw [hts, add_mul, add_assoc]
  refine ⟨?_, fun _ _ _ hb j => periodicUpwindDiffusionStep_mem_Icc hν hμ hcfl hb j,
    sum_periodicUpwindDiffusionStep ν μ, hlocal, ?_⟩
  · intro z hz j
    have h0 : 0 ≤ 1 - ν - 2 * μ := by linarith
    exact add_nonneg (add_nonneg (mul_nonneg h0 (hz j))
      (mul_nonneg (add_nonneg hν hμ) (hz (j - 1)))) (mul_nonneg hμ (hz (j + 1)))
  · intro n hn
    exact (hg n hn).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn hC))


/-- **Periodic upwind–diffusion scheme.** On `N ≥ 2` periodic nodes with positive
`ℓ, T, dx, dt` and `N * dx = ℓ`, let `a, D ≥ 0`, `ν = a * dt / dx`, and
`μ = D * dt / dx ^ 2`. Under `ν + 2 * μ ≤ 1`, the coefficients of
`periodicUpwindDiffusionStep` are nonnegative and sum to one. The step preserves
nonnegative data, every interval containing the old nodal values (hence their
minimum and maximum), and their sum. For `D = 0` it is the periodic upwind step.

For a classical `ℓ`-periodic solution of `uₜ + a uₓ = D uₓₓ`, assume `C²` time
traces on `[0, T]`, `C⁴` spatial lifts, and uniform bounds `Btt, Bxx, B4` on
`|uₜₜ|, |uₓₓ|, |uₓₓₓₓ|`. Time derivatives are taken within the closed interval,
and the indicated derivatives are jointly continuous on the cylinder, including
both time endpoints.
The exact values `w n j = u (j.val * dx) (n * dt)` are nodal samples. The finite-function
norm is the maximum absolute nodal error. With initial error at most `ε₀ ≥ 0`,
the local defect is at most `dt * C`, the error grows by at most `dt * C` per
step, and the error at `n * dt ≤ T` is at most `ε₀ + T * C`, where
`C = (dt * Btt + a * dx * Bxx + D * dx ^ 2 * B4 / 6) / 2`. The recurrence and
local estimates apply only to steps whose next time is at most `T`.

Sources: L. R. Hellevik, *Numerical Methods for Engineers*, NTNU, §7.3,
Equations (7.18)–(7.21), https://leifh.folk.ntnu.no/teaching/tkt4140/;
*Numerical Methods I*, University of Münster, Chapter 2, §2.2, upwind schemes
and CFL condition (2.7),
https://www.uni-muenster.de/imperia/md/content/physik_tp/lectures/ws2016-2017/num_methods_i/advection.pdf.
-/
theorem periodic_upwind_diffusion_scheme_properties {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {ℓ T dx dt a D : ℝ}
    (hℓ : 0 < ℓ) (hT : 0 < T) (hdx : 0 < dx) (hdt : 0 < dt)
    (hgrid : (N : ℝ) * dx = ℓ) (ha : 0 ≤ a) (hD : 0 ≤ D) :
    let ν := a * dt / dx
    let μ := D * dt / dx ^ 2
    let t (n : ℕ) := (n : ℝ) * dt
    ∀ (_hcfl : ν + 2 * μ ≤ 1),
    (0 ≤ ν ∧ 0 ≤ μ ∧ 0 ≤ 1 - ν - 2 * μ ∧ 0 ≤ ν + μ ∧
      (1 - ν - 2 * μ) + (ν + μ) + μ = 1) ∧
    (∀ z : ZMod N → ℝ, (∀ j, 0 ≤ z j) →
      ∀ j, 0 ≤ periodicUpwindDiffusionStep ν μ z j) ∧
    (∀ lo hi (z : ZMod N → ℝ), (∀ j, z j ∈ Set.Icc lo hi) →
      ∀ j, periodicUpwindDiffusionStep ν μ z j ∈ Set.Icc lo hi) ∧
    (∀ z : ZMod N → ℝ,
      ∑ j, periodicUpwindDiffusionStep ν μ z j = ∑ j, z j) ∧
    (D = 0 → ∀ (z : ZMod N → ℝ) (j : ZMod N),
      periodicUpwindDiffusionStep ν μ z j = (1 - ν) * z j + ν * z (j - 1)) ∧
    (∀ (u : ℝ → ℝ → ℝ) (v : ℕ → ZMod N → ℝ) (Btt Bxx B4 ε₀ : ℝ)
      (_hε₀ : 0 ≤ ε₀)
      (_hperiod : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x => u x t) ℓ)
      (_htime : ∀ x, ContDiffOn ℝ 2 (u x) (Set.Icc 0 T))
      (_hspace : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 4 (fun x => u x t))
      (_htime_cont : ∀ k : ℕ, k ≤ 2 →
        ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin k (u p.1) (Set.Icc 0 T) p.2)
          (Set.univ ×ˢ Set.Icc 0 T))
      (_hspace_cont : ∀ k : ℕ, k ≤ 4 →
        ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv k (fun x => u x p.2) p.1)
          (Set.univ ×ˢ Set.Icc 0 T))
      (_hpde : ∀ x t, t ∈ Set.Icc 0 T → derivWithin (u x) (Set.Icc 0 T) t +
        a * deriv (fun y => u y t) x = D * iteratedDeriv 2 (fun y => u y t) x)
      (_htt : ∀ x t, t ∈ Set.Icc 0 T → |iteratedDerivWithin 2 (u x) (Set.Icc 0 T) t| ≤ Btt)
      (_hxx : ∀ x t, t ∈ Set.Icc 0 T → |iteratedDeriv 2 (fun y => u y t) x| ≤ Bxx)
      (_hx4 : ∀ x t, t ∈ Set.Icc 0 T → |iteratedDeriv 4 (fun y => u y t) x| ≤ B4),
      let w (n : ℕ) (j : ZMod N) := u ((j.val : ℝ) * dx) (t n)
      let E (n : ℕ) := ‖v n - w n‖
      let C := (dt * Btt + a * dx * Bxx + D * dx ^ 2 * B4 / 6) / 2
      ∀ (_hstep : ∀ n, t (n + 1) ≤ T →
          v (n + 1) = periodicUpwindDiffusionStep ν μ (v n)) (_hinit : E 0 ≤ ε₀),
      (∀ n, t (n + 1) ≤ T →
        ‖w (n + 1) - periodicUpwindDiffusionStep ν μ (w n)‖ ≤ dt * C) ∧
      (∀ n, t (n + 1) ≤ T → E (n + 1) ≤ E n + dt * C) ∧
      (∀ n, t n ≤ T → E n ≤ ε₀ + T * C))
    := by
  have _ := hℓ
  intro ν μ t hcfl
  have hν : 0 ≤ ν := div_nonneg (mul_nonneg ha hdt.le) hdx.le
  have hμ : 0 ≤ μ := div_nonneg (mul_nonneg hD hdt.le) (sq_nonneg dx)
  refine ⟨⟨hν, hμ, by linarith, add_nonneg hν hμ, by ring⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz j
    have h0 : 0 ≤ 1 - ν - 2 * μ := by linarith
    exact add_nonneg (add_nonneg (mul_nonneg h0 (hz j))
      (mul_nonneg (add_nonneg hν hμ) (hz (j - 1)))) (mul_nonneg hμ (hz (j + 1)))
  · intro lo hi z hz j
    exact periodicUpwindDiffusionStep_mem_Icc hν hμ hcfl hz j
  · intro z
    exact sum_periodicUpwindDiffusionStep ν μ z
  · intro hD0 z j
    have hμ0 : μ = 0 := by
      change D * dt / dx ^ 2 = 0
      rw [hD0, zero_mul, zero_div]
    simp only [periodicUpwindDiffusionStep, hμ0]
    ring
  · intro u v Btt Bxx B4 ε₀ _ hperiod htime hspace _ _ hpde htt hxx hx4 w E C hstep hinit
    obtain ⟨-, -, -, hlocal, hfinal⟩ :=
      periodic_upwind_diffusion_scheme (ε₀ := ε₀) hN hgrid hT hdx hdt ha hD hperiod htime
        hspace hpde htt hxx hx4 hcfl hstep hinit
    refine ⟨hlocal, fun n hn => ?_, hfinal⟩
    change ‖v (n + 1) - w (n + 1)‖ ≤ ‖v n - w n‖ + dt * C
    rw [hstep n hn]
    calc
      _ ≤ ‖periodicUpwindDiffusionStep ν μ (v n) - periodicUpwindDiffusionStep ν μ (w n)‖ +
          ‖periodicUpwindDiffusionStep ν μ (w n) - w (n + 1)‖ := by
        rw [← sub_add_sub_cancel (periodicUpwindDiffusionStep ν μ (v n))
          (periodicUpwindDiffusionStep ν μ (w n)) (w (n + 1))]
        exact norm_add_le _ _
      _ ≤ _ := add_le_add (norm_periodicUpwindDiffusionStep_sub_le hν hμ hcfl _ _)
        ((norm_sub_rev _ _).trans_le (hlocal n hn))

end MathlibExt.Analysis.Numerical
