/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

/-! # Eliminating the exterior layer of an activator–inhibitor system

The physical normal coordinate `x` increases from the interior interface `0` to the reflecting
wall `L`. In the notation of Krause et al., `x = η ζ₁*`, `L = η F` and `k = √ρ`. We start from
the steady transverse equations: the inhibitor has zero second derivative, not arbitrary exterior
kinetics. Thus the results are exact for the one-dimensional layer problem, not a convergence
theorem for the original curved planar domain. For finite relaxation the interface condition is
Robin; the Dirichlet value is recovered in the large-relaxation limit with bounded normal flux.
-/

@[expose] public section

namespace Biology.HeterogeneousBoundaryLayer

open Set Filter
open scoped Topology

/-- The steady transverse equations in physical distance, measured from the interior outwards.
`L > 0` is the width of the exterior.
`p(L) = 0` and `q(L) = 0` are the reflecting wall conditions.
`u' = p` and `p' = ρ (u - R)` hold on `[0,L]` for the activator.
`v' = q` and `q' = 0` hold on `[0,L]` for the inhibitor.
All derivatives are taken within the closed interval; in particular the endpoint slopes are
one-sided. This predicate does not require a positive relaxation rate.
Sources: Krause, Klika, Maini, Headon & Gaffney, *Isolating Patterns in Open Reaction–Diffusion
Systems*, §2.1, inhibitor equation preceding (8) and (8), doi:10.1007/s11538-021-00913-4. -/
def IsSteadyLayer (ρ R L : ℝ) (u p v q : ℝ → ℝ) : Prop :=
  0 < L ∧ p L = 0 ∧ q L = 0 ∧ ∀ x ∈ Icc 0 L,
    HasDerivWithinAt u (p x) (Icc 0 L) x ∧
    HasDerivWithinAt p (ρ * (u x - R)) (Icc 0 L) x ∧
    HasDerivWithinAt v (q x) (Icc 0 L) x ∧ HasDerivWithinAt q 0 (Icc 0 L) x

private theorem eq_of_zero_slope {f : ℝ → ℝ} {L x y : ℝ}
    (h : ∀ z ∈ Icc 0 L, HasDerivWithinAt f 0 (Icc 0 L) z)
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) : f x = f y := by
  have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h
    (fun _ _ => le_of_eq (norm_zero : ‖(0 : ℝ)‖ = 0)) (convex_Icc 0 L) hy hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using b) (norm_nonneg _)))

-- Transport either exponential mode from the reflecting wall to the observation point.
private theorem transport_mode {ρ R L : ℝ} {u p v q : ℝ → ℝ}
    (h : IsSteadyLayer ρ R L u p v q) {r x : ℝ} (hr : ρ = r ^ 2) (hx : x ∈ Icc 0 L) :
    p x + r * (u x - R) = r * (u L - R) * Real.exp (r * (x - L)) := by
  obtain ⟨hL, hpL, _, hd⟩ := h
  let m (y : ℝ) := (p y + r * (u y - R)) * Real.exp (r * (x - y))
  have hm (y : ℝ) (hy : y ∈ Icc 0 L) : HasDerivWithinAt m 0 (Icc 0 L) y := by
    obtain ⟨hu, hp, _, _⟩ := hd y hy
    have he := (((hasDerivAt_id y).const_sub x).const_mul r).exp.hasDerivWithinAt
      (s := Icc 0 L)
    apply ((hp.add ((hu.sub_const R).const_mul r)).mul he).congr_deriv
    dsimp
    rw [hr]
    ring
  simpa [m, hpL] using eq_of_zero_slope hm hx (right_mem_Icc.mpr hL.le)

/-- The wall amplitude `A = u(L) - R` determines both exterior profiles.
`k > 0` is the square root of the relaxation rate.
`L > 0`, and the reflecting layer satisfies `u' = p`, `p' = k²(u-R)`, `v' = q`, `q' = 0`
on `[0,L]`, with `p(L) = q(L) = 0` and one-sided derivatives at the endpoints.
`0 ≤ x ≤ L` is the observation point.
Then `u(x) = R + A cosh(k(L-x))`, `p(x) = -k A sinh(k(L-x))`, `v(x) = v(L)` and `q(x) = 0`.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eqs. (8)–(10) and the preceding inhibitor calculation, doi:10.1007/s11538-021-00913-4. -/
theorem steadyProfiles {k R L x : ℝ} {u p v q : ℝ → ℝ} (hk : 0 < k)
    (h : IsSteadyLayer (k ^ 2) R L u p v q) (hx : x ∈ Icc 0 L) :
    u x = R + (u L - R) * Real.cosh (k * (L - x)) ∧
    p x = -k * (u L - R) * Real.sinh (k * (L - x)) ∧ v x = v L ∧ q x = 0 := by
  have plus := transport_mode h (r := k) rfl hx
  have minus := transport_mode h (r := -k) (by ring) hx
  rw [show k * (x - L) = -(k * (L - x)) by ring] at plus
  rw [show -k * (x - L) = k * (L - x) by ring] at minus
  obtain ⟨hL, _, hqL, hd⟩ := h
  have hq (y : ℝ) (hy : y ∈ Icc 0 L) : q y = 0 :=
    (eq_of_zero_slope (fun z hz => (hd z hz).2.2.2) hy (right_mem_Icc.mpr hL.le)).trans hqL
  refine ⟨?_, ?_, ?_, hq x hx⟩
  · apply mul_left_cancel₀ hk.ne' (a := k)
    rw [Real.cosh_eq]
    linear_combination (plus - minus) / 2
  · rw [Real.sinh_eq]
    linear_combination (plus + minus) / 2
  · apply eq_of_zero_slope _ hx (right_mem_Icc.mpr hL.le)
    exact fun z hz => (hd z hz).2.2.1.congr_deriv (hq z hz)

private theorem coshLayer {k R L A b : ℝ} (hL : 0 < L) :
    IsSteadyLayer (k ^ 2) R L (fun x => R + A * Real.cosh (k * (L - x)))
      (fun x => -k * A * Real.sinh (k * (L - x))) (fun _ => b) (fun _ => 0) := by
  refine ⟨hL, by simp, rfl, fun x _ => ?_⟩
  have d : HasDerivAt (fun y : ℝ => k * (L - y)) (-k) x := by
    simpa using ((hasDerivAt_id x).const_sub L).const_mul k
  refine ⟨((d.cosh.const_mul A).const_add R).hasDerivWithinAt.congr_deriv (by ring),
    (d.sinh.const_mul (-k * A)).hasDerivWithinAt.congr_deriv (by ring),
    hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩

/-- Elimination of the exterior layer gives a Robin and a Neumann condition at the interface.
`k > 0` is the square root of the relaxation rate.
`L > 0` is the exterior width.
For arbitrary concentrations `a, b` and normal slopes `j, d`, all measured at `0` in the
outward direction, these traces extend to solutions of `u'' = k²(u-R)`, `v'' = 0` on `[0,L]`
with zero wall slopes if and only if `j = -k tanh(kL)(a-R)` and `d = 0`. The inhibitor
concentration `b` is unrestricted.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eqs. (8)–(10), doi:10.1007/s11538-021-00913-4; the finite-width equivalence is derived here. -/
theorem exists_steadyLayer_iff {k R L a b j d : ℝ} (hk : 0 < k) (hL : 0 < L) :
    (∃ u p v q : ℝ → ℝ, IsSteadyLayer (k ^ 2) R L u p v q ∧
      u 0 = a ∧ p 0 = j ∧ v 0 = b ∧ q 0 = d) ↔
      j = -k * Real.tanh (k * L) * (a - R) ∧ d = 0 := by
  have hc := (Real.cosh_pos (k * L)).ne'
  constructor
  · rintro ⟨u, p, v, q, h, rfl, rfl, rfl, rfl⟩
    obtain ⟨hu, hp, _, hq⟩ := steadyProfiles hk h (left_mem_Icc.mpr hL.le)
    simp only [sub_zero] at hu hp
    refine ⟨?_, hq⟩
    rw [hp, hu, Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · rintro ⟨rfl, rfl⟩
    let A := (a - R) / Real.cosh (k * L)
    refine ⟨_, _, _, _, coshLayer (k := k) (R := R) (A := A) (b := b) hL, ?_, ?_, rfl, rfl⟩
    · simp [A, hc]
    · dsimp [A]
      rw [sub_zero, Real.tanh_eq_sinh_div_cosh]
      ring

/-- The displacement from `R` is the sum of a decaying exponential and its wall reflection.
`k > 0` is the square root of the relaxation rate.
`L > 0`, and `u'' = k²(u-R)`, `v'' = 0` on `[0,L]`, with both slopes zero at the wall.
`0 ≤ x ≤ L` is the observation point.
Then `u(x)-R = (u(0)-R) (exp(-kx) + exp(-k(2L-x))) / (1 + exp(-2kL))`.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eq. (9), doi:10.1007/s11538-021-00913-4; the two-exponential identity is derived here. -/
theorem reflectedDecay {k R L x : ℝ} {u p v q : ℝ → ℝ} (hk : 0 < k)
    (h : IsSteadyLayer (k ^ 2) R L u p v q) (hx : x ∈ Icc 0 L) :
    u x - R = (u 0 - R) * (Real.exp (-(k * x)) + Real.exp (-(k * (2 * L - x)))) /
      (1 + Real.exp (-(2 * k * L))) := by
  have factors (y : ℝ) : 2 * Real.cosh (k * (L - y)) * Real.exp (-(k * L)) =
      Real.exp (-(k * y)) + Real.exp (-(k * (2 * L - y))) := by
    rw [Real.cosh_eq]
    calc
      _ = Real.exp (k * (L - y)) * Real.exp (-(k * L)) +
          Real.exp (-(k * (L - y))) * Real.exp (-(k * L)) := by ring
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring
  have den := factors 0
  simp only [sub_zero, mul_zero, neg_zero, Real.exp_zero] at den
  have hz : k * (2 * L) = 2 * k * L := by ring
  rw [hz] at den
  apply (eq_div_iff (by positivity : 1 + Real.exp (-(2 * k * L)) ≠ 0)).2
  rw [(steadyProfiles hk h hx).1,
    (steadyProfiles hk h (left_mem_Icc.mpr h.1.le)).1, sub_zero, ← den, ← factors x]
  ring

/-- The interface slope controls the deviation of the activator throughout the layer.
`k > 0` is the square root of the relaxation rate.
`L > 0`, and `u'' = k²(u-R)`, `v'' = 0` on `[0,L]`, with both slopes zero at the wall.
`1 ≤ kL` means that the exterior is at least one decay length wide.
`0 ≤ x ≤ L` is any observation point.
Then `|u(x)-R| ≤ 2|p(0)|/k`, where `p(0)` is the outward activator slope.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eqs. (10)–(11) and estimate after (11), doi:10.1007/s11538-021-00913-4;
the explicit constant for `kL ≥ 1` is derived here. -/
theorem deviation_le {k R L x : ℝ} {u p v q : ℝ → ℝ} (hk : 0 < k)
    (h : IsSteadyLayer (k ^ 2) R L u p v q) (hthick : 1 ≤ k * L) (hx : x ∈ Icc 0 L) :
    |u x - R| ≤ 2 * |p 0| / k := by
  have hu := (steadyProfiles hk h hx).1
  have hp := (steadyProfiles hk h (left_mem_Icc.mpr h.1.le)).2.1
  rw [sub_zero] at hp
  have ht : 0 ≤ k * L := zero_le_one.trans hthick
  have hs : 1 ≤ Real.sinh (k * L) := hthick.trans (Real.self_le_sinh_iff.mpr ht)
  have he : Real.exp (-(k * L)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hc : Real.cosh (k * L) ≤ 2 * Real.sinh (k * L) := by
    linarith [Real.cosh_sub_sinh (x := k * L)]
  have hcx : Real.cosh (k * (L - x)) ≤ Real.cosh (k * L) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hx.2)), abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hx.1) hk.le
  rw [hu, add_sub_cancel_left, abs_mul, abs_of_pos (Real.cosh_pos _), hp, abs_mul, abs_mul,
    abs_neg, abs_of_pos hk, abs_of_nonneg (zero_le_one.trans hs)]
  apply (le_div_iff₀ hk).2
  calc
    _ ≤ (|u L - R| * (2 * Real.sinh (k * L))) * k := by gcongr; exact hcx.trans hc
    _ = _ := by ring

/-- Mixed Dirichlet–Neumann limit for the steady transverse equations with a common level `R`.
`kₙ > 0` for every `n`.
Each layer has width `Lₙ > 0` and satisfies `uₙ'' = kₙ²(uₙ-R)`, `vₙ'' = 0` on `[0,Lₙ]`,
with both slopes zero at the wall. Write `pₙ, qₙ` for the normal slopes.
`kₙ → ∞` as `n → ∞`.
`kₙ Lₙ ≥ 1` eventually.
`|pₙ(0)| ≤ M` eventually for a fixed real `M`.
`0 ≤ xₙ ≤ Lₙ` for every `n`.
Then `uₙ(xₙ) → R` and `qₙ(0) = 0` for every `n`.
Sources: Krause et al., *Isolating Patterns in Open Reaction–Diffusion Systems*, §2.1,
Eqs. (9)–(12), doi:10.1007/s11538-021-00913-4; sequence formulation derived here. -/
theorem mixedBoundaryLimit {k L x : ℕ → ℝ} {u p v q : ℕ → ℝ → ℝ} {R M : ℝ}
    (hk : ∀ n, 0 < k n) (h : ∀ n, IsSteadyLayer (k n ^ 2) R (L n) (u n) (p n) (v n) (q n))
    (hk_top : Tendsto k atTop atTop) (hL : ∀ᶠ n in atTop, 1 ≤ k n * L n)
    (hM : ∀ᶠ n in atTop, |p n 0| ≤ M) (hx : ∀ n, x n ∈ Icc 0 (L n)) :
    Tendsto (fun n => u n (x n)) atTop (𝓝 R) ∧ ∀ n, q n 0 = 0 := by
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε => ?_, fun n =>
    (steadyProfiles (hk n) (h n) (left_mem_Icc.mpr (h n).1.le)).2.2.2⟩
  filter_upwards [hL, hM, hk_top.eventually (eventually_gt_atTop (2 * M / ε))] with n hn hpn hkn
  rw [Real.dist_eq]
  apply (deviation_le (hk n) (h n) hn (hx n)).trans_lt
  apply (div_lt_iff₀ (hk n)).2
  linarith [(div_lt_iff₀ hε).mp hkn]

end Biology.HeterogeneousBoundaryLayer
