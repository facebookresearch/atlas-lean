/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Group.Constructions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Error of upwind transport in a finite pipe

For positive pipe length, time horizon, step size and speed, and at least one evolved node,
consider the first-order upwind scheme with exact left inflow and Courant number at most one.
For a jointly $C^2$ solution of the transport equation on the closed space–time rectangle,
bounds on the pure second partial derivatives give a local Taylor defect bound through the
final time. Given a nonnegative initial maximum-error bound, the CFL condition controls the
accumulated nodal error without any periodic extension of the data.

## References

- University of Münster, *Numerical Methods I*, Chapter 2, "Advection Equation", §2.2,
  equations (2.4) and (2.7): the positive-speed upwind rule and CFL condition.
  <https://www.uni-muenster.de/imperia/md/content/physik_tp/lectures/ws2016-2017/num_methods_i/advection.pdf>
- Leif Rune Hellevik, *Numerical Methods for Engineers*, §7.3, equations (7.18)–(7.21):
  bounds for a convex combination of grid values.
  <https://leifh.folk.ntnu.no/teaching/tkt4140/._main060.html#ch5:sec23>
- `MathlibExt.Analysis.first_order_propagation_remainder_bound`: the whole-line counterpart
  of the Taylor estimate used here.
-/

public section

open Set

namespace MathlibExt.Analysis.Numerical

private theorem abs_taylor_sub_le {f : ℝ → ℝ} {L x y B : ℝ}
    (hL : 0 < L) (hf : ContDiffOn ℝ 2 f (Icc 0 L)) (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L)
    (hB : ∀ z ∈ Icc 0 L, |iteratedDerivWithin 2 f (Icc 0 L) z| ≤ B) :
    |f y - (f x + derivWithin f (Icc 0 L) x * (y - x))| ≤ B / 2 * (y - x) ^ 2 := by
  by_cases hxy : x = y
  · simp [hxy]
  have hsub : uIcc x y ⊆ Icc 0 L := uIcc_subset_Icc hx hy
  have hdiff := hf.differentiableOn (by norm_num) x hx
  have hderiv := derivWithin_subset hsub ((uniqueDiffOn_uIcc hxy) x left_mem_uIcc) hdiff
  obtain ⟨z, hz, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hxy (hf.mono hsub)
  have hz' : z ∈ Icc 0 L := hsub (Ioo_subset_Icc_self hz)
  have huniq : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  have hzDiff := hf.contDiffAt (Filter.mem_of_superset (Icc_mem_nhds_iff.2 hz) hsub)
  have hbound : |iteratedDeriv 2 f z| ≤ B := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv huniq hzDiff hz']
    exact hB z hz'
  have hpoly : taylorWithinEval f 1 (uIcc x y) x y =
      f x + derivWithin f (Icc 0 L) x * (y - x) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_one, hderiv]
    simp [smul_eq_mul, mul_comm]
  rw [← hpoly, hrem, show (1 + 1 : ℕ) = 2 from rfl, Nat.factorial_two]
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (y - x)),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℕ))]
  calc
    _ ≤ B * (y - x) ^ 2 / (2 : ℕ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbound (sq_nonneg _))
        (Nat.cast_nonneg _)
    _ = _ := by norm_num [div_mul_eq_mul_div]

/-- **Error of upwind transport in a finite pipe.** Let `ℓ`, `T`, `dt` and `a` be positive and
`N > 0`. Put `dx = ℓ / N` and `ν = a * dt / dx` with `ν ≤ 1` (so `0 < ν ≤ 1`). Let `u` be
jointly $C^2$ on $[0,\ell]\times[0,T]$, satisfy $u_t+a u_x=0$ there, and have
$|u_{tt}|\le B_{tt}$ and $|u_{xx}|\le B_{xx}$ there. The partial derivatives are taken within
those closed slice intervals, including at their endpoints.

In the `Fin (N + 1)` indexing of `v` and `w`, index `0` is the exact inflow and the other
indices are the `N` evolved nodes. At time `t n = n * dt`, `w n j` is the exact value at
`j * dx`, not a cell average. For every step ending by `T`, `v` at each evolved node is the
weighted sum of its old value (weight `1 - ν`) and the old value at its left neighbour
(weight `ν`). The first such neighbour is the exact value `w n 0`, not a periodic wrap.
Assume the initial maximum nodal error is at most `ε₀ ≥ 0`.

The maximum absolute one-step defect of the exact samples and the increase in the maximum
absolute nodal error `E` are each at most `dt / 2 * (dt * Btt + a * dx * Bxx)` on each
such step. For every `n` with `t n ≤ T`, `E n ≤ ε₀ + T / 2 * (dt * Btt + a * dx * Bxx)`.

The stencil and CFL condition are from *Numerical Methods I*, §2.2, equations (2.4), (2.7);
the convex-weight bound uses the principle in Hellevik, §7.3, equations (7.18)–(7.21).
The finite-inflow error estimate follows from Taylor's theorem and these bounds. -/
theorem finite_pipe_upwind_error {N : ℕ} (hN : 0 < N) {ℓ T dt a Btt Bxx ε₀ : ℝ}
    (hℓ : 0 < ℓ) (hT : 0 < T) (hdt : 0 < dt) (ha : 0 < a) (_hε : 0 ≤ ε₀)
    {u : ℝ × ℝ → ℝ} {v : ℕ → Fin (N + 1) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc 0 ℓ ×ˢ Icc 0 T))
    (hpde : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 T,
      derivWithin (fun s => u (x, s)) (Icc 0 T) t +
        a * derivWithin (fun y => u (y, t)) (Icc 0 ℓ) x = 0)
    (htt : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 T,
      |iteratedDerivWithin 2 (fun s => u (x, s)) (Icc 0 T) t| ≤ Btt)
    (hxx : ∀ x ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 T,
      |iteratedDerivWithin 2 (fun y => u (y, t)) (Icc 0 ℓ) x| ≤ Bxx) :
    let dx := ℓ / (N : ℝ)
    let ν := a * dt / dx
    let t (n : ℕ) := (n : ℝ) * dt
    let w (n : ℕ) (j : Fin (N + 1)) := u ((j.val : ℝ) * dx, t n)
    let E (n : ℕ) := ‖fun i : Fin N => v n i.succ - w n i.succ‖
    let C := (dt * Btt + a * dx * Bxx) / 2
    ν ≤ 1 →
    (∀ n, t n ≤ T → v n 0 = w n 0) →
    (∀ n, t (n + 1) ≤ T → ∀ i : Fin N,
      v (n + 1) i.succ = (1 - ν) * v n i.succ + ν * v n i.castSucc) →
    E 0 ≤ ε₀ →
    (∀ n, t (n + 1) ≤ T →
      ‖fun i : Fin N => w (n + 1) i.succ - ((1 - ν) * w n i.succ + ν * w n i.castSucc)‖ ≤
        dt * C ∧ E (n + 1) ≤ E n + dt * C) ∧
    (∀ n, t n ≤ T → E n ≤ ε₀ + T * C) := by
  intro dx ν t w E C hν hin hstep hinit
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hdx : 0 < dx := div_pos hℓ hN'
  have hν₀ : 0 ≤ ν := (div_pos (mul_pos ha hdt) hdx).le
  have hνdx : ν * dx = a * dt := div_mul_cancel₀ _ hdx.ne'
  have hx (j : Fin (N + 1)) : (j.val : ℝ) * dx ∈ Icc 0 ℓ := by
    have hj : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    refine ⟨by positivity, (mul_le_mul_of_nonneg_right hj hdx.le).trans_eq ?_⟩
    exact mul_div_cancel₀ ℓ hN'.ne'
  have ht (n : ℕ) (hn : t n ≤ T) : t n ∈ Icc 0 T := ⟨by dsimp [t]; positivity, hn⟩
  have hts (n : ℕ) : t (n + 1) = t n + dt := by simp [t, Nat.cast_add, add_mul]
  have hBtt : 0 ≤ Btt := (abs_nonneg _).trans (htt 0 ⟨le_rfl, hℓ.le⟩ 0 ⟨le_rfl, hT.le⟩)
  have hBxx : 0 ≤ Bxx := (abs_nonneg _).trans (hxx 0 ⟨le_rfl, hℓ.le⟩ 0 ⟨le_rfl, hT.le⟩)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlocal : ∀ n, t (n + 1) ≤ T →
      ‖fun i : Fin N => w (n + 1) i.succ - ((1 - ν) * w n i.succ + ν * w n i.castSucc)‖ ≤
        dt * C := by
    intro n hn
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hdt.le hC)).2 fun i => ?_
    have hn₀ : t n ≤ T := by rw [hts] at hn; linarith
    let x := (i.succ.val : ℝ) * dx
    let y := (i.castSucc.val : ℝ) * dx
    have hyx : y - x = -dx := by simp [x, y, Nat.cast_add, add_mul]
    have htime : ContDiffOn ℝ 2 (fun s => u (x, s)) (Icc 0 T) :=
      hu.comp (contDiff_prodMk_right x).contDiffOn (fun _ hs => ⟨hx i.succ, hs⟩)
    have hspace : ContDiffOn ℝ 2 (fun z => u (z, t n)) (Icc 0 ℓ) :=
      hu.comp (contDiff_prodMk_left (t n)).contDiffOn (fun _ hz => ⟨hz, ht n hn₀⟩)
    let Ut := derivWithin (fun s => u (x, s)) (Icc 0 T) (t n)
    let Ux := derivWithin (fun z => u (z, t n)) (Icc 0 ℓ) x
    have htransport : Ut + a * Ux = 0 := hpde x (hx i.succ) (t n) (ht n hn₀)
    have htaylorT : |u (x, t (n + 1)) - (u (x, t n) + Ut * dt)| ≤ Btt / 2 * dt ^ 2 := by
      simpa only [hts, add_sub_cancel_left] using
        abs_taylor_sub_le hT htime (ht n hn₀) (ht (n + 1) hn) (htt x (hx i.succ))
    have htaylorX : |u (y, t n) - (u (x, t n) - Ux * dx)| ≤ Bxx / 2 * dx ^ 2 := by
      simpa only [hyx, mul_neg, ← sub_eq_add_neg, neg_sq] using
        abs_taylor_sub_le (x := x) (y := y) hℓ hspace (hx i.succ) (hx i.castSucc)
          (fun z hz => hxx z hz _ (ht n hn₀))
    have hcancel : Ut * dt + ν * (Ux * dx) = 0 := by
      linear_combination dt * htransport + Ux * hνdx
    change |u (x, t (n + 1)) - ((1 - ν) * u (x, t n) + ν * u (y, t n))| ≤ dt * C
    calc
      _ = |(u (x, t (n + 1)) - (u (x, t n) + Ut * dt)) -
          ν * (u (y, t n) - (u (x, t n) - Ux * dx))| := by
            congr 1
            linear_combination hcancel
      _ ≤ Btt / 2 * dt ^ 2 + ν * (Bxx / 2 * dx ^ 2) := by
        rw [← Real.norm_eq_abs] at htaylorT ⊢
        refine (norm_sub_le ..).trans (add_le_add htaylorT ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hν₀]
        exact mul_le_mul_of_nonneg_left htaylorX hν₀
      _ = dt * C := by
        dsimp [C]
        linear_combination Bxx * dx / 2 * hνdx
  have hprop : ∀ n, t (n + 1) ≤ T → E (n + 1) ≤ E n + dt * C := by
    intro n hn
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hdt.le hC))).2
      fun i => ?_
    have hn₀ : t n ≤ T := by rw [hts] at hn; linarith
    have hnodal : ∀ i : Fin N, |v n i.succ - w n i.succ| ≤ E n :=
      fun i => norm_le_pi_norm (fun j => v n j.succ - w n j.succ) i
    have hleft : |v n i.castSucc - w n i.castSucc| ≤ E n := by
      refine Fin.cases ?_ (fun j => ?_) i.castSucc
      · rw [hin n hn₀, sub_self, abs_zero]
        exact norm_nonneg _
      · exact hnodal j
    have hδ := (pi_norm_le_iff_of_nonneg (mul_nonneg hdt.le hC)).1 (hlocal n hn) i
    change |v (n + 1) i.succ - w (n + 1) i.succ| ≤ E n + dt * C
    rw [hstep n hn i]
    calc
      _ = |((1 - ν) * (v n i.succ - w n i.succ) + ν * (v n i.castSucc - w n i.castSucc)) -
          (w (n + 1) i.succ - ((1 - ν) * w n i.succ + ν * w n i.castSucc))| := by
            congr 1
            ring
      _ ≤ (1 - ν) * E n + ν * E n + dt * C := by
        refine (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans ?_) hδ)
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hν), abs_of_nonneg hν₀]
        exact add_le_add (mul_le_mul_of_nonneg_left (hnodal i) (sub_nonneg.mpr hν))
          (mul_le_mul_of_nonneg_left hleft hν₀)
      _ = E n + dt * C := by ring
  refine ⟨fun n hn => ⟨hlocal n hn, hprop n hn⟩, ?_⟩
  have hsum (n : ℕ) (hn : t n ≤ T) : E n ≤ ε₀ + t n * C := by
    induction n with
    | zero => simpa [t] using hinit
    | succ n ih =>
      have htn : t n ≤ T := by rw [hts] at hn; linarith
      calc
        E (n + 1) ≤ E n + dt * C := hprop n hn
        _ ≤ (ε₀ + t n * C) + dt * C := add_le_add (ih htn) le_rfl
        _ = ε₀ + t (n + 1) * C := by rw [hts, add_mul, add_assoc]
  exact fun n hn => (hsum n hn).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn hC))

end MathlibExt.Analysis.Numerical
