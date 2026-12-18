/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Sqrt


/-!
# Linear-response bound on current fluctuations

The edge function, currents, traffic, forces, conservative currents, rate functions, and
Markov-chain setting are defined here. For a conservative current in `Setting r π`, with
nonnegative rates, positive reverse rates, irreducibility, a positive normalized stationary
density, and nonzero stationary current on every edge, the contracted current rate is bounded by
the sum of quadratic edge costs. The proof uses concavity of the inverse hyperbolic sine,
rescaling by positive traffic, sign symmetry, the force identity, and the stationary density in
the infimum. The force identity also gives the edge entropy production
`j^π F = 2 j^π arsinh (j^π / a^π)` (`meanCurrent_mul_force`).

Sources: T. R. Gingrich, J. M. Horowitz, N. Perunov and J. L. England, "Dissipation bounds all
steady-state current fluctuations", Phys. Rev. Lett. 116 (2016) 120601, Eqs. (3), (8)–(12)
(arXiv:1512.02212).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted

open Finset
open scoped ENNReal

variable {N : ℕ}

/-- The level-2.5 edge function
`Ψ(j, j̄, a) = j (arsinh (j/a) - arsinh (j̄/a)) - (√(a² + j²) - √(a² + j̄²))` (Eq. (10)). -/
noncomputable def psi (j jbar a : ℝ) : ℝ :=
  j * (Real.arsinh (j / a) - Real.arsinh (jbar / a)) -
    (Real.sqrt (a ^ 2 + j ^ 2) - Real.sqrt (a ^ 2 + jbar ^ 2))

/-- The current `j^p(y, z) = p(y) r(y, z) - p(z) r(z, y)` of a function `p` on the states, for
arbitrary real `p` and `r`; when `p` is a probability density it is the mean current of `p`. -/
def meanCurrent (r : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (y z : Fin N) : ℝ :=
  p y * r y z - p z * r z y

/-- The traffic `a^p(y, z) = 2 √(p(y) p(z) r(y, z) r(z, y))` of a function `p` on the states,
for arbitrary real `p` and `r` (the source takes `p` a probability density). -/
noncomputable def traffic (r : Fin N → Fin N → ℝ) (p : Fin N → ℝ) (y z : Fin N) : ℝ :=
  2 * Real.sqrt (p y * p z * r y z * r z y)

/-- The force `F(y, z) = ln (π(y) r(y, z) / (π(z) r(z, y)))`. -/
noncomputable def force (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) (y z : Fin N) : ℝ :=
  Real.log (π y * r y z / (π z * r z y))

/-- The edges `y < z` with positive rate. -/
noncomputable def edges (r : Fin N → Fin N → ℝ) : Finset (Fin N × Fin N) :=
  univ.filter fun e => e.1 < e.2 ∧ 0 < r e.1 e.2

/-- A conservative current: antisymmetric, zero off the edges of positive rate, and with zero
net flow out of every state. -/
def Conservative (r : Fin N → Fin N → ℝ) (j : Fin N → Fin N → ℝ) : Prop :=
  (∀ y z, j z y = -j y z) ∧ (∀ y z, r y z = 0 → j y z = 0) ∧ ∀ y, ∑ z, j y z = 0

/-- The level-2.5 rate function `I(p, j) = ∑_{y<z} Ψ(j(y, z), j^p(y, z), a^p(y, z))` (Eq. (9)). -/
noncomputable def levelTwoFiveRate (r : Fin N → Fin N → ℝ) (p : Fin N → ℝ)
    (j : Fin N → Fin N → ℝ) : ℝ :=
  ∑ e ∈ edges r, psi (j e.1 e.2) (meanCurrent r p e.1 e.2) (traffic r p e.1 e.2)

open Classical in
/-- The contracted current rate function `I(j) = inf_p I(p, j)`, with values in `[0, ∞]`: for a
conservative current `j` it is the infimum of `I(p, j)` over positive probability densities `p`,
and for a non-conservative current it is `+∞`, as in the source. Each `I(p, j)` is a sum of terms
`Ψ(j, j^p, a^p)` over the edges; for nonnegative rates (as in `Setting`), a positive `p` and a
conservative `j`, every term is nonnegative, since `Ψ(·, j̄, a)` is convex and nonnegative for
`a > 0`, and an edge with `a^p = 0` has zero reverse rate, where a conservative `j` vanishes. -/
noncomputable def currentRate (r : Fin N → Fin N → ℝ) (j : Fin N → Fin N → ℝ) : ℝ≥0∞ :=
  if Conservative r j then
    ⨅ (p : Fin N → ℝ) (_ : (∀ y, 0 < p y) ∧ ∑ y, p y = 1), ENNReal.ofReal (levelTwoFiveRate r p j)
  else ⊤

/-- The setting, the source's (p. 1, before Eq. (1)): an ergodic chain. Its rates `r ≥ 0` have
`r(z, y) > 0` whenever `r(y, z) > 0`, and any two states are joined by a chain of transitions of
positive rate (irreducibility, which with finitely many states makes the stationary law unique);
`π` is a positive stationary probability law (`∑_y π(y) r(y, z) = π(z) ∑_y r(z, y)` for every
`z`), so the unique one; and the stationary current `j^π(y, z)` is nonzero on every edge `y < z`
of positive rate. -/
structure Setting (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) : Prop where
  r_nonneg : ∀ y z, 0 ≤ r y z
  r_symm_pos : ∀ y z, 0 < r y z → 0 < r z y
  irreducible : ∀ y z, Relation.ReflTransGen (fun a b => 0 < r a b) y z
  π_pos : ∀ y, 0 < π y
  sum_π : ∑ y, π y = 1
  stationary : ∀ z, ∑ y, π y * r y z = π z * ∑ y, r z y
  current_ne_zero : ∀ e ∈ edges r, meanCurrent r π e.1 e.2 ≠ 0

private lemma arsinh_concave : ConcaveOn ℝ (Set.Ici 0) Real.arsinh := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    Real.continuous_arsinh.continuousOn Real.differentiable_arsinh.differentiableOn
  intro x hx y hy hxy
  rw [(Real.hasDerivAt_arsinh x).deriv, (Real.hasDerivAt_arsinh y).deriv]
  have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
  have hs : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (1 + y ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  exact inv_anti₀ (by positivity) hs

private lemma psi_one_bound_pos (x b : ℝ) (hb : 0 < b) :
    psi x b 1 ≤ (x - b) ^ 2 * Real.arsinh b / (2 * b) := by
  let D : ℝ → ℝ := fun t => (t ^ 2 + b ^ 2) * Real.arsinh b / (2 * b) -
    t * Real.arsinh t + Real.sqrt (1 + t ^ 2) - Real.sqrt (1 + b ^ 2)
  have hD (t : ℝ) : HasDerivAt D (t * Real.arsinh b / b - Real.arsinh t) t := by
    have hs : Real.sqrt (1 + t ^ 2) ≠ 0 := ne_of_gt (by positivity)
    have hd := (((((hasDerivAt_id t).pow 2).add_const (b ^ 2)).mul_const
      (Real.arsinh b)).div_const (2 * b)).sub
      ((hasDerivAt_id t).mul (Real.hasDerivAt_arsinh t))
    have hd' := (hd.add ((((hasDerivAt_id t).pow 2).const_add 1).sqrt
      (by dsimp; positivity))).sub_const (Real.sqrt (1 + b ^ 2))
    convert hd' using 1 <;> dsimp [D]
    field_simp
    ring
  have hratio : AntitoneOn (fun t : ℝ => Real.arsinh t / t) (Set.Ioi 0) := by
    intro u hu v hv huv
    simpa [slope_def_field] using
      arsinh_concave.antitoneOn_slope_gt (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
        ⟨hu.le, hu⟩ ⟨hv.le, hv⟩ huv
  have hmin : IsMinOn D (Set.Ici 0) b := by
    apply isMinOn_Ici_of_deriv (hD 0).continuousAt (hD b).continuousAt
      (fun t _ => (hD t).differentiableAt.differentiableWithinAt)
      (fun t _ => (hD t).differentiableAt.differentiableWithinAt)
    · intro t ht
      rw [(hD t).deriv]
      have hh := (mul_le_mul_of_nonneg_left (hratio ht.1 hb ht.2.le) ht.1.le)
      exact sub_nonpos.mpr (by
        simpa only [← mul_div_assoc, mul_div_cancel_left₀ _ ht.1.ne'] using hh)
    · intro t ht
      rw [(hD t).deriv]
      have ht0 := hb.trans ht
      have hh := (mul_le_mul_of_nonneg_left (hratio hb ht0 ht.le) ht0.le)
      exact sub_nonneg.mpr (by
        simpa only [← mul_div_assoc, mul_div_cancel_left₀ _ ht0.ne'] using hh)
  have hzero : D b = 0 := by
    dsimp [D]
    field_simp
    ring
  have hnonneg : 0 ≤ D x := by
    rcases le_total 0 x with hx | hx
    · simpa [hzero] using hmin hx
    · have heven : D (-x) = D x := by simp [D, Real.arsinh_neg]
      simpa [hzero, heven] using hmin (neg_nonneg.mpr hx)
  unfold psi
  simp only [div_one, one_pow] at ⊢
  dsimp [D] at hnonneg
  have heq : (x - b) ^ 2 * Real.arsinh b / (2 * b) -
      (x * (Real.arsinh x - Real.arsinh b) -
        (Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + b ^ 2))) = D x := by
    dsimp [D]
    field_simp
    ring
  linarith

private lemma psi_one_bound (x b : ℝ) (hb : b ≠ 0) :
    psi x b 1 ≤ (x - b) ^ 2 * Real.arsinh b / (2 * b) := by
  rcases lt_or_gt_of_ne hb with hb | hb
  · have hh := psi_one_bound_pos (-x) (-b) (neg_pos.mpr hb)
    have hpsi : psi (-x) (-b) 1 = psi x b 1 := by
      simp only [psi, neg_div, Real.arsinh_neg, neg_sq]
      ring
    have hcost : (-x - -b) ^ 2 * Real.arsinh (-b) / (2 * -b) =
        (x - b) ^ 2 * Real.arsinh b / (2 * b) := by
      rw [Real.arsinh_neg]
      ring
    simpa only [hpsi, hcost] using hh
  · exact psi_one_bound_pos x b hb

private lemma psi_bound (j b a : ℝ) (ha : 0 < a) (hb : b ≠ 0) :
    psi j b a ≤ (j - b) ^ 2 * Real.arsinh (b / a) / (2 * b) := by
  have hs (x : ℝ) : Real.sqrt (a ^ 2 + x ^ 2) =
      a * Real.sqrt (1 + (x / a) ^ 2) := by
    calc
      Real.sqrt (a ^ 2 + x ^ 2) = Real.sqrt (a ^ 2 * (1 + (x / a) ^ 2)) := by
        congr 1
        field_simp
      _ = a * Real.sqrt (1 + (x / a) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hscale : psi j b a = a * psi (j / a) (b / a) 1 := by
    unfold psi
    rw [hs j, hs b]
    simp only [div_one, one_pow]
    field_simp
  rw [hscale]
  have hh := mul_le_mul_of_nonneg_left
    (psi_one_bound (j / a) (b / a) (div_ne_zero hb ha.ne')) ha.le
  convert hh using 1
  field_simp

private lemma log_force (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    Real.log (u / v) = 2 * Real.arsinh ((u - v) / (2 * Real.sqrt (u * v))) := by
  have hs : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (mul_pos hu hv)
  have hss : Real.sqrt (u * v) ^ 2 = u * v := Real.sq_sqrt (mul_pos hu hv).le
  have hroot : Real.sqrt (1 + ((u - v) / (2 * Real.sqrt (u * v))) ^ 2) =
      (u + v) / (2 * Real.sqrt (u * v)) := by
    rw [show 1 + ((u - v) / (2 * Real.sqrt (u * v))) ^ 2 =
      ((u + v) / (2 * Real.sqrt (u * v))) ^ 2 by
        field_simp
        nlinarith]
    exact Real.sqrt_sq (by positivity)
  apply Real.exp_injective
  rw [Real.exp_log (div_pos hu hv), two_mul, Real.exp_add, Real.exp_arsinh, hroot]
  field_simp
  nlinarith

/-- **Linear-response bound on current fluctuations** (Gingrich et al. 2016, Eq. (3)). In the
setting `Setting r π` (an ergodic chain: rates `r ≥ 0` with positive reverse rates on edges and
any two states joined by a chain of transitions of positive rate; its positive stationary
probability law `π`; and nonzero stationary current on every edge of positive rate), for every
conservative current `j`,
`I(j) ≤ ∑_{y<z} (j(y, z) - j^π(y, z))² σ^π(y, z) / (4 j^π(y, z)²)` in `[0, ∞]` (the right side is
a nonnegative real number), with `σ^π = j^π F`, the sum over edges `y < z` of positive rate, and
`I(j) = inf_p I(p, j)`.

Source: Gingrich, Horowitz, Perunov and England (2016), Eq. (3). -/
public theorem currentRate_le (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) (h : Setting r π)
    (j : Fin N → Fin N → ℝ) (hj : Conservative r j) :
    currentRate r j ≤ ENNReal.ofReal (∑ e ∈ edges r, (j e.1 e.2 - meanCurrent r π e.1 e.2) ^ 2 *
      (meanCurrent r π e.1 e.2 * force r π e.1 e.2) / (4 * meanCurrent r π e.1 e.2 ^ 2))
    := by
  classical
  have hlevel : levelTwoFiveRate r π j ≤
      ∑ e ∈ edges r, (j e.1 e.2 - meanCurrent r π e.1 e.2) ^ 2 *
        (meanCurrent r π e.1 e.2 * force r π e.1 e.2) /
          (4 * meanCurrent r π e.1 e.2 ^ 2) := by
    apply Finset.sum_le_sum
    intro e he
    have hr : 0 < r e.1 e.2 := (Finset.mem_filter.mp he).2.2
    have hu : 0 < π e.1 * r e.1 e.2 := mul_pos (h.π_pos _) hr
    have hv : 0 < π e.2 * r e.2 e.1 := mul_pos (h.π_pos _) (h.r_symm_pos _ _ hr)
    have ht : traffic r π e.1 e.2 =
        2 * Real.sqrt ((π e.1 * r e.1 e.2) * (π e.2 * r e.2 e.1)) := by
      unfold traffic
      congr 2
      ring
    have hforce : force r π e.1 e.2 =
        2 * Real.arsinh (meanCurrent r π e.1 e.2 / traffic r π e.1 e.2) := by
      rw [force, meanCurrent, ht]
      exact log_force _ _ hu hv
    have ha : 0 < traffic r π e.1 e.2 := by rw [ht]; positivity
    have hb := h.current_ne_zero e he
    have hh := psi_bound (j e.1 e.2) (meanCurrent r π e.1 e.2)
      (traffic r π e.1 e.2) ha hb
    rw [hforce]
    convert hh using 1
    field_simp
    ring
  calc
    currentRate r j ≤ ENNReal.ofReal (levelTwoFiveRate r π j) := by
      rw [currentRate, ite_eq_left hj]
      exact iInf_le_of_le π (iInf_le_of_le ⟨h.π_pos, h.sum_π⟩ le_rfl)
    _ ≤ _ := ENNReal.ofReal_le_ofReal hlevel

/-- **Edge entropy production** (Gingrich et al. 2016, after Eq. (12)). In the setting
`Setting r π` (an ergodic chain, its stationary law `π`, and a nonzero stationary current on every
edge of positive rate), on every edge of positive rate, `r(y, z) > 0`, the stationary current and
the force satisfy
`j^π(y, z) F(y, z) = 2 j^π(y, z) arsinh (j^π(y, z) / a^π(y, z))`: the source's
`σ^π = 2 j^π arcsinh (j^π / a^π)` for the steady state. `Setting` gives `r(z, y) > 0`
(`r_symm_pos`) and `π(y), π(z) > 0` (`π_pos`).

Source: Gingrich, Horowitz, Perunov and England (2016), text after Eq. (12), in the setting of
p. 1. -/
public theorem meanCurrent_mul_force (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) (h : Setting r π)
    (y z : Fin N) (hyz : 0 < r y z) :
    meanCurrent r π y z * force r π y z =
      2 * meanCurrent r π y z * Real.arsinh (meanCurrent r π y z / traffic r π y z) := by
  have hu : 0 < π y * r y z := mul_pos (h.π_pos _) hyz
  have hv : 0 < π z * r z y := mul_pos (h.π_pos _) (h.r_symm_pos _ _ hyz)
  have ht : traffic r π y z = 2 * Real.sqrt ((π y * r y z) * (π z * r z y)) := by
    unfold traffic
    congr 2
    ring
  rw [force, meanCurrent, ht, log_force _ _ hu hv]
  ring

end WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted
