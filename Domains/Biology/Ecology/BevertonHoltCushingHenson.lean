/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.AffineRecurrence

/-!
# Periodic Beverton–Holt dynamics

For constant inherent growth `ν > 1` and positive carrying capacities `K t` of period
`p > 0`, the Beverton–Holt recurrence has exactly one positive initial population that
returns to itself after `p` steps. Its orbit attracts every orbit with positive initial
population: the difference at time `t` tends to zero. Time is discrete, and populations and
carrying capacities use the same units. The period need not be least; in particular, the
same argument covers constant carrying capacity with `p = 1`.

## References

* J. M. Cushing and Shandelle M. Henson, *A Periodically Forced Beverton–Holt Equation*,
  Journal of Difference Equations and Applications 8 (2002), 1119–1120, assertion (a).
  https://doi.org/10.1080/1023619021000053980
* Saber Elaydi and Robert J. Sacker, *Nonautonomous Beverton-Holt equations and the
  Cushing-Henson conjectures*, Journal of Difference Equations and Applications 11 (2005),
  337–346, §4, the fixed-point argument for the first conjecture.
  https://doi.org/10.1080/10236190412331335418
* Saber Elaydi and Robert J. Sacker, *Global stability of periodic orbits of non-autonomous
  difference equations and population biology*, Journal of Differential Equations 208 (2005),
  258–273. https://doi.org/10.1016/j.jde.2003.10.024
* Stevo Stević, *A Short Proof of the Cushing-Henson Conjecture*, Discrete Dynamics in Nature
  and Society (2006), Article ID 37264, 1–5, equations (1.2)–(1.4) and Remark 1.4.
  The proof uses the reciprocal change of variables from this argument.
  https://doi.org/10.1155/DDNS/2006/37264

## Implementation notes

The homogeneous difference formula uses `IsAffineRecurrence.eq_pow_mul_add_geom_sum`
from `MathlibExt.Algebra.AffineRecurrence` with zero forcing.
-/

@[expose] public section

namespace Domains.Biology.Ecology.BevertonHoltCushingHenson

open Filter Topology

/-- The **Beverton–Holt map** `x ↦ ν K x / (K + (ν - 1) x)`. -/
noncomputable def bevertonHolt (ν K x : ℝ) : ℝ :=
  ν * K * x / (K + (ν - 1) * x)

/-- The solution of `x_{t+1} = ν K_t x_t / (K_t + (ν - 1) x_t)` with `x_0 = x₀`. -/
noncomputable def orbit (ν : ℝ) (K : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => bevertonHolt ν (K t) (orbit ν K x₀ t)

/-- **Initial population.** The Beverton–Holt orbit at time zero equals `x₀`. -/
theorem orbit_zero (ν : ℝ) (K : ℕ → ℝ) (x₀ : ℝ) : orbit ν K x₀ 0 = x₀ := rfl

/-- **Beverton–Holt update.** The population at time `t + 1` is the rational update of the
population at `t`, using the carrying capacity at `t`. -/
theorem orbit_succ (ν : ℝ) (K : ℕ → ℝ) (x₀ : ℝ) (t : ℕ) :
    orbit ν K x₀ (t + 1) = ν * K t * orbit ν K x₀ t / (K t + (ν - 1) * orbit ν K x₀ t) := rfl

private theorem orbit_pos {ν : ℝ} (hν : 1 < ν) {K : ℕ → ℝ} (hK : ∀ t, 0 < K t)
    {x : ℝ} (hx : 0 < x) (t : ℕ) : 0 < orbit ν K x t := by
  have hν₀ : 0 < ν := zero_lt_one.trans hν
  have hν₁ : 0 < ν - 1 := sub_pos.mpr hν
  induction t with
  | zero => simpa only [orbit_zero] using hx
  | succ t ih =>
      rw [orbit_succ]
      have := hK t
      positivity

private theorem inv_orbit_succ {ν : ℝ} (hν : 1 < ν) {K : ℕ → ℝ} (hK : ∀ t, 0 < K t)
    {x : ℝ} (hx : 0 < x) (t : ℕ) :
    (orbit ν K x (t + 1))⁻¹ = ν⁻¹ * (orbit ν K x t)⁻¹ + (ν - 1) / (ν * K t) := by
  have hν₀ : 0 < ν := zero_lt_one.trans hν
  rw [orbit_succ, inv_div]
  field_simp [hν₀.ne', (hK t).ne', (orbit_pos hν hK hx t).ne']

/-- **First Cushing–Henson theorem** (Elaydi and Sacker, J. Differential Equations). For
`ν > 1`, `p ≥ 1` and a `p`-periodic sequence of carrying capacities `K_t > 0`, there is a unique
`x₀ > 0` whose solution is `p`-periodic, and every positive solution approaches it.

Sources: Cushing and Henson (2002), Conjecture 1; Elaydi and Sacker (2005, J. Difference Equ.
Appl.), §4. -/
theorem exists_unique_periodic_attractor {ν : ℝ} (hν : 1 < ν) {p : ℕ}
    (hp : 0 < p) {K : ℕ → ℝ} (hK : ∀ t, 0 < K t) (hKp : Function.Periodic K p) :
    ∃ x₀, 0 < x₀ ∧ Function.Periodic (orbit ν K x₀) p ∧
      (∀ y₀, 0 < y₀ → Function.Periodic (orbit ν K y₀) p → y₀ = x₀) ∧
      ∀ y₀, 0 < y₀ → Tendsto (fun t => orbit ν K y₀ t - orbit ν K x₀ t) atTop (𝓝 0) := by
  let a : ℝ := ν⁻¹
  let b (t : ℕ) : ℝ := (ν - 1) / (ν * K t)
  have hν₀ : 0 < ν := zero_lt_one.trans hν
  have ha : 0 < a := inv_pos.mpr hν₀
  have ha₁ : a < 1 := inv_lt_one_of_one_lt₀ hν
  have hb (t : ℕ) : 0 < b t := div_pos (sub_pos.mpr hν) (mul_pos hν₀ (hK t))
  -- The affine intercept is the trajectory of the reciprocal update starting at zero.
  let c : ℕ → ℝ := Nat.rec 0 (fun t z => a * z + b t)
  have hc₀ : c 0 = 0 := rfl
  have hc_succ (t : ℕ) : c (t + 1) = a * c t + b t := rfl
  have hc_nonneg (t : ℕ) : 0 ≤ c t := by
    induction t with
    | zero => simp only [hc₀, le_refl]
    | succ t ih =>
        rw [hc_succ]
        exact add_nonneg (mul_nonneg ha.le ih) (hb t).le
  have hc_pos : 0 < c p := by
    cases p with
    | zero => exact (Nat.lt_irrefl 0 hp).elim
    | succ t =>
        rw [hc_succ]
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hc_nonneg t)) (hb t)
  have hform {x : ℝ} (hx : 0 < x) (t : ℕ) :
      (orbit ν K x t)⁻¹ = a ^ t * x⁻¹ + c t := by
    have hrec : MathlibExt.AffineRecurrence.IsAffineRecurrence a 0
        (fun n => (orbit ν K x n)⁻¹ - c n) := by
      intro n
      change (orbit ν K x (n + 1))⁻¹ - c (n + 1) = a * ((orbit ν K x n)⁻¹ - c n) + 0
      rw [show (orbit ν K x (n + 1))⁻¹ = a * (orbit ν K x n)⁻¹ + b n from
        inv_orbit_succ hν hK hx n, hc_succ]
      ring
    apply sub_eq_iff_eq_add.mp
    simpa only [hc₀, orbit_zero, sub_zero, zero_mul, add_zero] using
      hrec.eq_pow_mul_add_geom_sum t
  have hden : 0 < 1 - a ^ p := sub_pos.mpr (pow_lt_one₀ ha.le ha₁ hp.ne')
  let z := c p / (1 - a ^ p)
  have hz : 0 < z := div_pos hc_pos hden
  have hz_mul : z * (1 - a ^ p) = c p := div_mul_cancel₀ _ hden.ne'
  have hz_fix : a ^ p * z + c p = z := by linarith only [hz_mul]
  let x₀ := z⁻¹
  have hx₀ : 0 < x₀ := inv_pos.mpr hz
  have hreturn : orbit ν K x₀ p = x₀ := by
    apply inv_injective
    rw [hform hx₀ p]
    simpa only [x₀, inv_inv] using hz_fix
  have hxper : Function.Periodic (orbit ν K x₀) p := by
    intro t
    induction t with
    | zero => simpa only [Nat.zero_add, orbit_zero] using hreturn
    | succ t ih =>
        rw [show t + 1 + p = (t + p) + 1 by omega, orbit_succ ν K x₀ (t + p),
          orbit_succ ν K x₀ t, hKp t, ih]
  refine ⟨x₀, hx₀, hxper, ?_, ?_⟩
  · intro y₀ hy₀ hyper
    have hy : (orbit ν K y₀ p)⁻¹ = y₀⁻¹ := by
      simpa only [Nat.zero_add, orbit_zero] using congrArg Inv.inv (hyper 0)
    rw [hform hy₀ p] at hy
    apply inv_injective
    rw [show x₀⁻¹ = z by exact inv_inv z, eq_div_iff hden.ne']
    linarith only [hy]
  · intro y₀ hy₀
    -- Periodic forcing gives a positive lower bound for both reciprocal trajectories.
    obtain ⟨i, _, hmin⟩ := Finset.exists_min_image (Finset.range p) b
      ⟨0, Finset.mem_range.mpr hp⟩
    have hbmin (t : ℕ) : b i ≤ b t := by
      calc
        b i ≤ b (t % p) := hmin (t % p) (Finset.mem_range.mpr (Nat.mod_lt t hp))
        _ = b t := congrArg (fun k : ℝ => (ν - 1) / (ν * k)) (hKp.map_mod_nat t)
    have hlower {x : ℝ} (hx : 0 < x) (t : ℕ) : b i ≤ (orbit ν K x (t + 1))⁻¹ := by
      rw [inv_orbit_succ hν hK hx]
      exact (hbmin t).trans (le_add_of_nonneg_left (mul_nonneg ha.le
        (inv_nonneg.mpr (orbit_pos hν hK hx t).le)))
    have hlimit : Tendsto (fun t : ℕ => a ^ t * |x₀⁻¹ - y₀⁻¹| / (b i) ^ 2) atTop (𝓝 0) := by
      have hpow : Tendsto (fun t : ℕ => a ^ t) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha₁
      simpa only [zero_mul, zero_div] using (hpow.mul_const |x₀⁻¹ - y₀⁻¹|).div_const ((b i) ^ 2)
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlimit
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hx := orbit_pos hν hK hx₀ (n + 1)
    have hy := orbit_pos hν hK hy₀ (n + 1)
    have hinv : orbit ν K y₀ (n + 1) - orbit ν K x₀ (n + 1) =
        ((orbit ν K x₀ (n + 1))⁻¹ - (orbit ν K y₀ (n + 1))⁻¹) /
          ((orbit ν K x₀ (n + 1))⁻¹ * (orbit ν K y₀ (n + 1))⁻¹) := by
      field_simp [hx.ne', hy.ne']
    have hdiff : (orbit ν K x₀ (n + 1))⁻¹ - (orbit ν K y₀ (n + 1))⁻¹ =
        a ^ (n + 1) * (x₀⁻¹ - y₀⁻¹) := by
      rw [hform hx₀, hform hy₀]
      ring
    simp only [Function.comp_apply]
    rw [hinv, abs_div, hdiff, abs_mul, abs_of_nonneg (pow_nonneg ha.le _),
      abs_of_pos (mul_pos (inv_pos.mpr hx) (inv_pos.mpr hy))]
    apply div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg ha.le _) (abs_nonneg _))
      (pow_pos (hb i) _)
    rw [pow_two]
    exact mul_le_mul (hlower hx₀ n) (hlower hy₀ n) (hb i).le (inv_pos.mpr hx).le

end Domains.Biology.Ecology.BevertonHoltCushingHenson
