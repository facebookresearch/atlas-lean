/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Logistic
public import MathlibExt.Dynamics.EquilibriumStability
public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Basic

/-!
# A two-fleet fishery with quadratic harvesting

A fish stock `N` grows logistically, with intrinsic rate `r` and carrying capacity `K`, and is
harvested at the rate `q E N²` by effort `E` with catchability `q`, so that
`N' = r N (1 - N / K) - q E N² = r N (1 - N / K₀)` with `K₀ = r K / (r + q E K)`. Two fleets
choose efforts `E₁, E₂ ≥ 0`, share the sustainable harvest `H(E₁ + E₂)` in proportion to effort,
sell it at price `P` and pay `C` per unit of effort (Sorouri, Eshaghi Gordji and Memarbashi,
Section 2).

For `r, K, q, P, C > 0` this file proves their analysis: `K₀` is globally asymptotically stable
for `N(0) > 0`; each fleet's best response to the other's effort is unique, given by Cardano's
formula below a threshold effort and `0` at or above it; and the Nash equilibria are the
intersections of the two best-response curves. In their numerical example, where they find the
equilibrium `(1, 1)` numerically, it derives that `(1, 1)` is the only Nash equilibrium, that its
total harvest is also obtained with a quarter of its total effort (the exact efforts recomputed
from their (2.3)), and that both fleets do better at that lower effort.

## Main definitions

* `IsSolution`: solutions on `[0, ∞)` of the logistic equation with quadratic harvesting.
* `equilibriumStock`: the positive equilibrium `K₀`.
* `sustainableHarvest`: the sustainable harvest `H(E)`.
* `fisheryGame`: the two fleets' effort game.
* `bestResponse`: the best-response effort.

## Main results

* `two_fleet_fishery_nash_equilibrium`: stability, best responses, Nash equilibria and the
  numerical example.

## References

* E. Sorouri, M. Eshaghi Gordji, R. Memarbashi, *An analysis of a fishing model with nonlinear
  harvesting function*, Int. J. Nonlinear Anal. Appl. 11 (2020) 73–80; arXiv:1905.05823,
  Section 2.
-/

@[expose] public section

open Real Filter Set MathlibExt.GameTheory MathlibExt.Biology.Dynamics.Logistic
open scoped NNReal Topology

namespace Domains.Biology.Ecology.TwoFleetFishery

/-! ### The model -/

/-- **Solutions of the fishery's harvested logistic equation.** `N` solves
`N' = r N (1 - N / K) - q E N²` (`x / 0 = 0`) on `[0, ∞)`: at every `t ≥ 0` it has the derivative
`r N(t) (1 - N(t) / K) - q E N(t)²` within `[0, ∞)`, one-sided at `t = 0`.

Source: Sorouri, Eshaghi Gordji and Memarbashi (2019), Section 2. -/
def IsSolution (r K q E : ℝ) (N : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt N (r * N t * (1 - N t / K) - q * E * N t ^ 2) (Ici 0) t

/-- **Equilibrium stock of the fishery with quadratic harvesting.** At effort `E` it is
`K₀ = r K / (r + q E K)`, which is `0` when `r + q E K = 0` (`x / 0 = 0`).

Source: Sorouri, Eshaghi Gordji and Memarbashi (2019), Section 2. -/
noncomputable def equilibriumStock (r K q E : ℝ) : ℝ := r * K / (r + q * E * K)

/-- **Sustainable harvest of the fishery with quadratic harvesting.** At effort `E` it is the
harvest `q E N²` at the equilibrium stock `N = equilibriumStock r K q E`.

Source: Sorouri, Eshaghi Gordji and Memarbashi (2019), Section 2. -/
noncomputable def sustainableHarvest (r K q E : ℝ) : ℝ := q * E * equilibriumStock r K q E ^ 2

/-- **The two-fleet fishery game.** Fleets `0` and `1` choose efforts `E 0, E 1 ≥ 0`, and fleet
`j` receives `q P r² K² E j / (r + q (E 0 + E 1) K)² - C E j` (`x / 0 = 0`).

Source: Sorouri, Eshaghi Gordji and Memarbashi (2019), Section 2. -/
noncomputable def fisheryGame (r K q P C : ℝ) : StrategicGame (Fin 2) (fun _ => ℝ≥0) where
  payoff j E := q * P * r ^ 2 * K ^ 2 * (E j : ℝ) / (r + q * ((E 0 : ℝ) + E 1) * K) ^ 2 -
    C * E j
  strategy_nonempty _ := ⟨0⟩

/-- **Best-response effort in the two-fleet fishery game.** For the other fleet's effort `e`, with
`A = r² P / (q C)`, `β = r / (q K) + e` and `s = √(β² + A / 27)`, it is Cardano's expression
`(A (β + s))^{1/3} - (A (s - β))^{1/3} - β` when `e < r (√(P / (q C)) - 1 / (q K))`, and `0`
otherwise (`x / 0 = 0`, `√x = 0` for `x < 0`; `^{1/3}` is `Real.rpow`).

Source: Sorouri, Eshaghi Gordji and Memarbashi (2019), Section 2. -/
noncomputable def bestResponse (r K q P C e : ℝ) : ℝ :=
  let A := r ^ 2 * P / (q * C)
  let β := r / (q * K) + e
  let s := √(β ^ 2 + A / 27)
  if e < r * (√(P / (q * C)) - 1 / (q * K)) then
    (A * (β + s)) ^ (1 / 3 : ℝ) - (A * (s - β)) ^ (1 / 3 : ℝ) - β
  else 0

/-! ### The stock: logistic form and global stability -/

section Stock

variable {r K q E : ℝ}

-- The equilibrium stock is positive for every effort `E ≥ 0`.
theorem equilibriumStock_pos (hr : 0 < r) (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E) :
    0 < equilibriumStock r K q E := by
  unfold equilibriumStock
  positivity

-- Quadratic harvesting rescales the carrying capacity to `K₀`.
theorem growth_eq_logistic (hr : 0 < r) (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E) (N : ℝ) :
    r * N * (1 - N / K) - q * E * N ^ 2 = r * N * (1 - N / equilibriumStock r K q E) := by
  have hD : 0 < r + q * E * K := by positivity
  unfold equilibriumStock
  field_simp
  ring

-- Every solution with `N(0) > 0` is the logistic curve with rate `r` and capacity `K₀`.
theorem IsSolution.eq_logistic {N : ℝ → ℝ} (hN : IsSolution r K q E N) (hr : 0 < r)
    (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E) (h0 : 0 < N 0) {t : ℝ} (ht : 0 ≤ t) :
    N t = logistic r (equilibriumStock r K q E) (N 0) t := by
  have hK₀ := equilibriumStock_pos hr hK hq hE
  refine eqOn_logistic_of_hasDerivWithinAt (T := t) hK₀ h0 hr.le ?_ ?_ rfl ⟨ht, le_rfl⟩
  · exact fun s hs => (hN s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  · intro s hs
    have h := (hN s hs.1).mono (Ici_subset_Ici.2 hs.1)
    rwa [growth_eq_logistic hr hK hq hE] at h

-- The logistic curve with rate `r` and capacity `K₀` solves the harvested equation.
theorem isSolution_logistic (hr : 0 < r) (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E) {x₀ : ℝ}
    (hx₀ : 0 < x₀) : IsSolution r K q E (logistic r (equilibriumStock r K q E) x₀) := by
  have hK₀ := equilibriumStock_pos hr hK hq hE
  intro t ht
  have hden := logistic_denom_pos hK₀ hx₀ (Or.inl (mul_nonneg hr.le ht))
  rw [growth_eq_logistic hr hK hq hE]
  exact (hasDerivAt_logistic hK₀.ne' hden.ne').hasDerivWithinAt

private theorem abs_logistic_sub_le {r K₀ x₀ t : ℝ} (hr : 0 ≤ r) (hK₀ : 0 < K₀) (hx₀ : 0 < x₀)
    (ht : 0 ≤ t) : |logistic r K₀ x₀ t - K₀| ≤ |x₀ - K₀| := by
  have he : 1 ≤ exp (r * t) := one_le_exp_iff.2 (mul_nonneg hr ht)
  have hD : K₀ ≤ K₀ + x₀ * (exp (r * t) - 1) := by nlinarith
  have hDpos : 0 < K₀ + x₀ * (exp (r * t) - 1) := by linarith
  have hsub : logistic r K₀ x₀ t - K₀ = K₀ * (x₀ - K₀) / (K₀ + x₀ * (exp (r * t) - 1)) := by
    unfold logistic
    field_simp
    ring
  rw [hsub, abs_div, abs_mul, abs_of_pos hK₀, abs_of_pos hDpos, div_le_iff₀ hDpos, mul_comm]
  exact mul_le_mul_of_nonneg_left hD (abs_nonneg _)

-- The equilibrium stock is globally asymptotically stable for `N(0) > 0`.
theorem isGloballyStable_equilibriumStock (hr : 0 < r) (hK : 0 < K) (hq : 0 ≤ q) (hE : 0 ≤ E) :
    MathlibExt.Dynamics.EquilibriumStability.IsGloballyStable (IsSolution r K q E)
      (equilibriumStock r K q E) (Ioi 0) := by
  have hK₀ := equilibriumStock_pos hr hK hq hE
  refine ⟨fun ε hε => ⟨ε, hε, fun N hN h0 hδ t ht => ?_⟩, fun N hN h0 => ?_⟩
  · rw [hN.eq_logistic hr hK hq hE h0 ht]
    exact (abs_logistic_sub_le hr.le hK₀ h0 ht).trans_lt hδ
  · refine (tendsto_logistic_atTop hr h0).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hN.eq_logistic hr hK hq hE h0 ht).symm

end Stock

/-! ### Best responses and Nash equilibria -/

section Game

-- A fleet's payoff divided by `C`, in the reduced variables `A` and `β`.
private noncomputable def g (A β x : ℝ) : ℝ := A * x / (x + β) ^ 2 - x

private theorem g_zero (A β : ℝ) : g A β 0 = 0 := by simp [g]

private theorem g_lt_of_root {A β xs x : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hroot : (xs + β) ^ 3 = A * (β - xs)) (hx : 0 < x + β) (hne : x ≠ xs) :
    g A β x < g A β xs := by
  have hb : 0 < xs + β := by
    by_contra! h
    have h1 : 0 < β - xs := by linarith
    have h2 : (xs + β) ^ 3 ≤ 0 := by
      have : (xs + β) ^ 3 = (xs + β) * (xs + β) ^ 2 := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
    nlinarith [mul_pos hA h1]
  have hc : 0 < β - xs := by
    have : 0 < (xs + β) ^ 3 := by positivity
    nlinarith
  have hsq : 0 < (x - xs) ^ 2 := by
    have : x - xs ≠ 0 := sub_ne_zero.2 hne
    positivity
  have hdiff : g A β xs - g A β x =
      (x - xs) * (A * ((x + β) * (xs + β) - β * (x + β) - β * (xs + β)) +
        (x + β) ^ 2 * (xs + β) ^ 2) / ((x + β) ^ 2 * (xs + β) ^ 2) := by
    unfold g
    field_simp
    ring
  have hprod : (x - xs) * (A * ((x + β) * (xs + β) - β * (x + β) - β * (xs + β)) +
        (x + β) ^ 2 * (xs + β) ^ 2) * (β - xs) =
      (xs + β) ^ 2 * (x - xs) ^ 2 * ((x + β) * (β - xs) + (xs + β) * β) := by
    linear_combination (-(x - xs) * ((x + β) * (xs + β) - β * (x + β) - β * (xs + β))) * hroot
  have h3 : 0 < (x + β) * (β - xs) + (xs + β) * β := by
    have := mul_pos hx hc
    have := mul_pos hb hβ
    linarith
  have h4 : 0 < (x - xs) * (A * ((x + β) * (xs + β) - β * (x + β) - β * (xs + β)) +
        (x + β) ^ 2 * (xs + β) ^ 2) * (β - xs) := by
    rw [hprod]
    exact mul_pos (mul_pos (pow_pos hb 2) hsq) h3
  have h5 := (mul_pos_iff_of_pos_right hc).1 h4
  rw [← sub_pos, hdiff]
  exact div_pos h5 (mul_pos (pow_pos hx 2) (pow_pos hb 2))

private theorem g_lt_zero {A β x : ℝ} (hβ : 0 < β) (hAβ : A ≤ β ^ 2) (hx : 0 < x) :
    g A β x < 0 := by
  unfold g
  have h1 : 0 < (x + β) ^ 2 := by positivity
  rw [sub_neg, div_lt_iff₀ h1]
  have h2 : 0 < (x + β) ^ 2 - A := by nlinarith
  nlinarith [mul_pos hx h2]

private theorem eq_of_root {A β x y : ℝ} (hA : 0 < A) (hx : (x + β) ^ 3 = A * (β - x))
    (hy : (y + β) ^ 3 = A * (β - y)) : x = y := by
  have hfac : (x - y) * ((x + β) ^ 2 + (x + β) * (y + β) + (y + β) ^ 2 + A) = 0 := by
    linear_combination hx - hy
  have hpos : 0 < (x + β) ^ 2 + (x + β) * (y + β) + (y + β) ^ 2 + A := by
    nlinarith [sq_nonneg (x + β + (y + β)), sq_nonneg (x + β), sq_nonneg (y + β)]
  have := (mul_eq_zero.1 hfac).resolve_right hpos.ne'
  linarith

-- Cardano's formula: `y = (A (β + s))^{1/3} - (A (s - β))^{1/3}` solves `y³ = A (2 β - y)`.
private theorem cardano_root {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) :
    ((A * (β + √(β ^ 2 + A / 27))) ^ (1 / 3 : ℝ) -
        (A * (√(β ^ 2 + A / 27) - β)) ^ (1 / 3 : ℝ)) ^ 3 =
      A * (2 * β - ((A * (β + √(β ^ 2 + A / 27))) ^ (1 / 3 : ℝ) -
        (A * (√(β ^ 2 + A / 27) - β)) ^ (1 / 3 : ℝ))) := by
  have hs : β < √(β ^ 2 + A / 27) := (Real.lt_sqrt hβ.le).2 (by linarith)
  have hss : √(β ^ 2 + A / 27) ^ 2 = β ^ 2 + A / 27 := Real.sq_sqrt (by positivity)
  have h1 : 0 ≤ A * (β + √(β ^ 2 + A / 27)) := by positivity
  have h2 : 0 ≤ A * (√(β ^ 2 + A / 27) - β) := mul_nonneg hA.le (by linarith)
  have hu3 : ((A * (β + √(β ^ 2 + A / 27))) ^ (1 / 3 : ℝ)) ^ 3 = A * (β + √(β ^ 2 + A / 27)) := by
    simpa [one_div] using Real.rpow_inv_natCast_pow h1 (n := 3) (by norm_num)
  have hw3 : ((A * (√(β ^ 2 + A / 27) - β)) ^ (1 / 3 : ℝ)) ^ 3 = A * (√(β ^ 2 + A / 27) - β) := by
    simpa [one_div] using Real.rpow_inv_natCast_pow h2 (n := 3) (by norm_num)
  have huw : (A * (β + √(β ^ 2 + A / 27))) ^ (1 / 3 : ℝ) *
      (A * (√(β ^ 2 + A / 27) - β)) ^ (1 / 3 : ℝ) = A / 3 := by
    have h : ((A * (β + √(β ^ 2 + A / 27))) ^ (1 / 3 : ℝ) *
        (A * (√(β ^ 2 + A / 27) - β)) ^ (1 / 3 : ℝ)) ^ 3 = (A / 3) ^ 3 := by
      rw [mul_pow, hu3, hw3]
      linear_combination A ^ 2 * hss
    exact (pow_left_inj₀ (mul_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _))
      (by positivity) (by norm_num)).1 h
  linear_combination hu3 - hw3 - 3 * ((A * (β + √(β ^ 2 + A / 27))) ^ (1 / 3 : ℝ) -
    (A * (√(β ^ 2 + A / 27) - β)) ^ (1 / 3 : ℝ)) * huw

variable {r K q P C : ℝ}

private theorem threshold_iff (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) {e : ℝ} (he : 0 ≤ e) :
    e < r * (√(P / (q * C)) - 1 / (q * K)) ↔ (r / (q * K) + e) ^ 2 < r ^ 2 * P / (q * C) := by
  have hsqrt : √(r ^ 2 * P / (q * C)) = r * √(P / (q * C)) := by
    rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [← Real.lt_sqrt (by positivity), hsqrt, mul_sub, mul_one_div]
  constructor <;> intro h <;> linarith

private theorem bestResponse_spec (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P)
    (hC : 0 < C) {e : ℝ} (he : 0 ≤ e) (hlt : e < r * (√(P / (q * C)) - 1 / (q * K))) :
    bestResponse r K q P C e =
        (r ^ 2 * P / (q * C) * (r / (q * K) + e +
            √((r / (q * K) + e) ^ 2 + r ^ 2 * P / (q * C) / 27))) ^ (1 / 3 : ℝ) -
          (r ^ 2 * P / (q * C) * (√((r / (q * K) + e) ^ 2 + r ^ 2 * P / (q * C) / 27) -
            (r / (q * K) + e))) ^ (1 / 3 : ℝ) - (r / (q * K) + e) ∧
      (bestResponse r K q P C e + (r / (q * K) + e)) ^ 3 =
        r ^ 2 * P / (q * C) * (r / (q * K) + e - bestResponse r K q P C e) ∧
      0 < bestResponse r K q P C e := by
  have hA : 0 < r ^ 2 * P / (q * C) := by positivity
  have hβ : 0 < r / (q * K) + e := by positivity
  have hval : bestResponse r K q P C e =
      (r ^ 2 * P / (q * C) * (r / (q * K) + e +
          √((r / (q * K) + e) ^ 2 + r ^ 2 * P / (q * C) / 27))) ^ (1 / 3 : ℝ) -
        (r ^ 2 * P / (q * C) * (√((r / (q * K) + e) ^ 2 + r ^ 2 * P / (q * C) / 27) -
          (r / (q * K) + e))) ^ (1 / 3 : ℝ) - (r / (q * K) + e) := by
    simp only [bestResponse, hlt, ↓reduceIte]
  have hroot : (bestResponse r K q P C e + (r / (q * K) + e)) ^ 3 =
      r ^ 2 * P / (q * C) * (r / (q * K) + e - bestResponse r K q P C e) := by
    rw [hval]
    linear_combination cardano_root hA hβ
  refine ⟨hval, hroot, ?_⟩
  have hβA := (threshold_iff (P := P) (C := C) hr hK hq he).1 hlt
  by_contra! hx
  set x := bestResponse r K q P C e
  set β := r / (q * K) + e
  set A := r ^ 2 * P / (q * C)
  have h1 : (x + β) ^ 3 - β ^ 3 = x * ((x + β) ^ 2 + (x + β) * β + β ^ 2) := by ring
  have h2 : 0 ≤ (x + β) ^ 2 + (x + β) * β + β ^ 2 := by
    nlinarith [sq_nonneg (x + β + β / 2), sq_nonneg β]
  have h3 : x * ((x + β) ^ 2 + (x + β) * β + β ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx h2
  nlinarith [mul_nonneg hA.le (neg_nonneg.2 hx), mul_pos hβ (sub_pos.2 hβA)]

private theorem bestResponse_of_le {e : ℝ} (hle : r * (√(P / (q * C)) - 1 / (q * K)) ≤ e) :
    bestResponse r K q P C e = 0 := by
  simp only [bestResponse, not_lt.2 hle, ↓reduceIte]

private theorem payoff_eq_g (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hC : 0 < C) {e : ℝ}
    (he : 0 ≤ e) (x : ℝ≥0) :
    q * P * r ^ 2 * K ^ 2 * (x : ℝ) / (r + q * ((x : ℝ) + e) * K) ^ 2 - C * x =
      C * g (r ^ 2 * P / (q * C)) (r / (q * K) + e) x := by
  have h1 : 0 < (x : ℝ) + (r / (q * K) + e) := by positivity
  have h2 : r + q * ((x : ℝ) + e) * K = q * K * ((x : ℝ) + (r / (q * K) + e)) := by
    field_simp
    ring
  rw [h2]
  unfold g
  field_simp

-- The maximisers of a fleet's payoff, for the other fleet's effort `e ≥ 0`.
private theorem isMax_iff (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    {e : ℝ} (he : 0 ≤ e) (t : ℝ≥0) :
    (∀ t' : ℝ≥0, q * P * r ^ 2 * K ^ 2 * (t' : ℝ) / (r + q * ((t' : ℝ) + e) * K) ^ 2 - C * t' ≤
        q * P * r ^ 2 * K ^ 2 * (t : ℝ) / (r + q * ((t : ℝ) + e) * K) ^ 2 - C * t) ↔
      (t : ℝ) = bestResponse r K q P C e := by
  simp only [payoff_eq_g hr hK hq hC he, mul_le_mul_iff_of_pos_left hC]
  have hA : 0 < r ^ 2 * P / (q * C) := by positivity
  have hβ : 0 < r / (q * K) + e := by positivity
  by_cases hlt : e < r * (√(P / (q * C)) - 1 / (q * K))
  · obtain ⟨-, hroot, hpos⟩ := bestResponse_spec hr hK hq hP hC he hlt
    constructor
    · intro h
      by_contra hne
      have h1 := g_lt_of_root hA hβ hroot (by positivity) hne
      have h2 := h ⟨bestResponse r K q P C e, hpos.le⟩
      exact absurd h2 (not_le.2 h1)
    · intro ht t'
      rw [ht]
      by_cases h' : (t' : ℝ) = bestResponse r K q P C e
      · rw [h']
      · exact (g_lt_of_root hA hβ hroot (by positivity) h').le
  · rw [bestResponse_of_le (not_lt.1 hlt)]
    have hAβ : r ^ 2 * P / (q * C) ≤ (r / (q * K) + e) ^ 2 :=
      not_lt.1 fun h => hlt ((threshold_iff (P := P) (C := C) hr hK hq he).2 h)
    constructor
    · intro h
      by_contra hne
      have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.coe_nonneg (Ne.symm hne)
      have h1 := g_lt_zero hβ hAβ htpos
      have h2 := h 0
      rw [NNReal.coe_zero, g_zero] at h2
      linarith
    · intro ht t'
      rw [ht, g_zero]
      rcases eq_or_lt_of_le t'.coe_nonneg with h | h
      · rw [← h, g_zero]
      · exact (g_lt_zero hβ hAβ h).le

-- Fleet `0`'s best responses.
theorem isBestResponse_zero_iff (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P)
    (hC : 0 < C) (σ : Fin 2 → ℝ≥0) (t : ℝ≥0) :
    (fisheryGame r K q P C).IsBestResponse 0 σ t ↔ (t : ℝ) = bestResponse r K q P C (σ 1) := by
  have key := isMax_iff hr hK hq hP hC (σ 1).coe_nonneg t
  unfold StrategicGame.IsBestResponse
  simpa [fisheryGame, Function.update_self,
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)] using key

-- Fleet `1`'s best responses.
theorem isBestResponse_one_iff (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P)
    (hC : 0 < C) (σ : Fin 2 → ℝ≥0) (t : ℝ≥0) :
    (fisheryGame r K q P C).IsBestResponse 1 σ t ↔ (t : ℝ) = bestResponse r K q P C (σ 0) := by
  have key := isMax_iff hr hK hq hP hC (σ 0).coe_nonneg t
  unfold StrategicGame.IsBestResponse
  simpa [fisheryGame, Function.update_self,
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), add_comm] using key

-- Nash equilibria are the intersections of the two best-response curves.
theorem isNash_iff (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (σ : Fin 2 → ℝ≥0) :
    (fisheryGame r K q P C).IsNash σ ↔
      (σ 0 : ℝ) = bestResponse r K q P C (σ 1) ∧ (σ 1 : ℝ) = bestResponse r K q P C (σ 0) := by
  unfold StrategicGame.IsNash
  rw [Fin.forall_fin_two, isBestResponse_zero_iff hr hK hq hP hC,
    isBestResponse_one_iff hr hK hq hP hC]

-- Each fleet's payoff is the value of its effort-proportional share of the sustainable harvest,
-- less its cost (`0 / 0 = 0` when both efforts vanish).
theorem payoff_eq_share (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (E : Fin 2 → ℝ≥0) (j : Fin 2) :
    (fisheryGame r K q P C).payoff j E =
      P * ((E j : ℝ) / ((E 0 : ℝ) + E 1) * sustainableHarvest r K q ((E 0 : ℝ) + E 1)) -
        C * E j := by
  simp only [fisheryGame, sustainableHarvest, equilibriumStock]
  have h0 := (E 0).coe_nonneg
  have h1 := (E 1).coe_nonneg
  rcases eq_or_lt_of_le (add_nonneg h0 h1) with h | h
  · have hj : (E j : ℝ) = 0 := by
      fin_cases j
      · simp only [Fin.zero_eta]; linarith
      · simp only [Fin.mk_one]; linarith
    rw [hj]
    simp
  · have hD : 0 < r + q * ((E 0 : ℝ) + E 1) * K := by positivity
    field_simp

end Game

/-! ### The numerical example -/

section Example

private theorem sqrt27_pos : 0 < √(27 : ℝ) := by positivity

private theorem example_qC : (1 : ℝ) / √27 * (1 / √27) = 1 / 27 := by
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]

private theorem example_qK : (1 : ℝ) / √27 * √27 = 1 := one_div_mul_cancel sqrt27_pos.ne'

private theorem example_threshold :
    (1 : ℝ) * (√(1 / (1 / √27 * (1 / √27))) - 1 / (1 / √27 * √27)) = √27 - 1 := by
  rw [example_qC, example_qK]
  norm_num

-- Below the threshold `√27 - 1`, the example's best response is positive and solves
-- `(x + 1 + e)³ = 27 (1 + e - x)`; at or above it, it is `0`.
private theorem example_spec {e : ℝ} (he : 0 ≤ e) (hlt : e < √27 - 1) :
    0 < bestResponse 1 √27 (1 / √27) 1 (1 / √27) e ∧
      (bestResponse 1 √27 (1 / √27) 1 (1 / √27) e + (1 + e)) ^ 3 =
        27 * (1 + e - bestResponse 1 √27 (1 / √27) 1 (1 / √27) e) := by
  have hlt' : e < 1 * (√(1 / (1 / √27 * (1 / √27))) - 1 / (1 / √27 * √27)) := by
    rw [example_threshold]
    exact hlt
  obtain ⟨-, hroot, hpos⟩ :=
    bestResponse_spec one_pos sqrt27_pos (by positivity) one_pos (by positivity) he hlt'
  have hA : (1 : ℝ) ^ 2 * 1 / (1 / √27 * (1 / √27)) = 27 := by
    rw [example_qC]
    norm_num
  have hβ : (1 : ℝ) / (1 / √27 * √27) = 1 := by
    rw [example_qK]
    norm_num
  rw [hA, hβ] at hroot
  exact ⟨hpos, hroot⟩

private theorem example_of_le {e : ℝ} (hle : √27 - 1 ≤ e) :
    bestResponse 1 √27 (1 / √27) 1 (1 / √27) e = 0 :=
  bestResponse_of_le (by rw [example_threshold]; exact hle)

-- In the example, `(1, 1)` is the only Nash equilibrium.
private theorem example_isNash_iff (σ : Fin 2 → ℝ≥0) :
    (fisheryGame 1 √27 (1 / √27) 1 (1 / √27)).IsNash σ ↔ σ = fun _ => 1 := by
  have h2 : (2 : ℝ) < √27 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [isNash_iff one_pos sqrt27_pos (by positivity) one_pos (by positivity)]
  have hB1 : bestResponse 1 √27 (1 / √27) 1 (1 / √27) 1 = 1 := by
    obtain ⟨-, hroot⟩ := example_spec (e := 1) zero_le_one (by linarith)
    exact eq_of_root (A := 27) (by norm_num) hroot (by norm_num)
  constructor
  · rintro ⟨h0, h1⟩
    have hx := (σ 0).coe_nonneg
    have hy := (σ 1).coe_nonneg
    have key : (σ 0 : ℝ) = 1 ∧ (σ 1 : ℝ) = 1 := by
      rcases lt_or_ge (σ 1 : ℝ) (√27 - 1) with hy' | hy'
      · obtain ⟨hpx, hrx⟩ := example_spec hy hy'
        rw [← h0] at hpx hrx
        rcases lt_or_ge (σ 0 : ℝ) (√27 - 1) with hx' | hx'
        · obtain ⟨hpy, hry⟩ := example_spec hx hx'
          rw [← h1] at hpy hry
          have hxy : (σ 0 : ℝ) = σ 1 := by linear_combination (hrx - hry) / 54
          rw [← hxy] at hrx
          have hfac : ((σ 0 : ℝ) - 1) * ((2 * σ 0 + 1) ^ 2 + 3 * (2 * σ 0 + 1) + 9) = 0 := by
            linear_combination hrx / 2
          have hpos : 0 < (2 * (σ 0 : ℝ) + 1) ^ 2 + 3 * (2 * σ 0 + 1) + 9 := by positivity
          have h01 : (σ 0 : ℝ) = 1 := by
            have := (mul_eq_zero.1 hfac).resolve_right hpos.ne'
            linarith
          exact ⟨h01, by rw [← hxy, h01]⟩
        · have hy0 : (σ 1 : ℝ) = 0 := by rw [h1]; exact example_of_le hx'
          rw [hy0] at hrx
          nlinarith [pow_pos (show (0 : ℝ) < σ 0 + (1 + 0) by linarith) 3]
      · have hx0 : (σ 0 : ℝ) = 0 := by rw [h0]; exact example_of_le hy'
        obtain ⟨hpy, hry⟩ := example_spec hx (by rw [hx0]; linarith)
        rw [← h1, hx0] at hry
        nlinarith [pow_pos (show (0 : ℝ) < σ 1 + (1 + 0) by linarith) 3]
    funext i
    fin_cases i
    · exact NNReal.coe_eq_one.1 key.1
    · exact NNReal.coe_eq_one.1 key.2
  · rintro rfl
    simp only [NNReal.coe_one]
    exact ⟨hB1.symm, hB1.symm⟩

private theorem example_harvest (E : ℝ) (hE : 0 ≤ E) :
    sustainableHarvest 1 √27 (1 / √27) E = √27 * E / (1 + E) ^ 2 := by
  have hs := sqrt27_pos
  have h1 : (1 : ℝ) + 1 / √27 * E * √27 = 1 + E := by field_simp
  have h2 : (0 : ℝ) < 1 + E := by linarith
  unfold sustainableHarvest equilibriumStock
  rw [h1]
  field_simp

private theorem example_payoff (j : Fin 2) (x : ℝ≥0) :
    (fisheryGame 1 √27 (1 / √27) 1 (1 / √27)).payoff j (fun _ => x) =
      √27 * x / (1 + 2 * x) ^ 2 - x / √27 := by
  have hs := sqrt27_pos
  have h1 : (1 : ℝ) + 1 / √27 * ((x : ℝ) + x) * √27 = 1 + 2 * x := by field_simp; ring
  simp only [fisheryGame]
  rw [h1]
  have h2 : (0 : ℝ) < 1 + 2 * x := by positivity
  field_simp

end Example

/-! ### The proposition -/

/-- **Nash equilibrium of a two-fleet fishery with quadratic harvesting.** Let
`r, K, q, P, C > 0`; fleets are `0` and `1`, with efforts `E 0, E 1 ≥ 0`.

1. For every effort `E ≥ 0`: `r N (1 - N / K) - q E N² = r N (1 - N / K₀)` for all `N`, where
   `K₀ = r K / (r + q E K)` (`equilibriumStock`); `K₀ > 0` and `N = K₀` is an equilibrium; `K₀`
   is globally asymptotically stable for `N(0) > 0`, that is, Lyapunov stable for and attracting
   every solution on `[0, ∞)` (`IsSolution`) with `N(0) > 0`; and the sustainable harvest, the
   harvest `q E N²` at `N = K₀`, is `H(E) = q E (r K / (r + q E K))²`.
2. Fleet `j`'s payoff `q P r² K² E j / (r + q (E 0 + E 1) K)² - C E j` equals
   `P (E j / (E 0 + E 1)) H(E 0 + E 1) - C E j`, with `0 / 0 = 0` when both efforts vanish.
3. For the other fleet's effort `e ≥ 0` let `A = r² P / (q C)`, `β = r / (q K) + e`,
   `s = √(β² + A / 27)`, and let `B(e)` (`bestResponse`) be `0` unless
   `e < r (√(P / (q C)) - 1 / (q K))`. Below that threshold,
   `B(e) = (A (β + s))^{1/3} - (A (s - β))^{1/3} - β`, which is Cardano's formula
   `(A (β + s))^{1/3} + (A (β - s))^{1/3} - β` with the real cube root of `A (β - s) < 0`;
   `B(e) > 0`; and `B(e)` is the unique real root of `x³ + 3 β x² + (3 β² + A) x = A β - β³`.
   For every profile, the efforts maximising fleet `0`'s payoff (its best responses) are exactly
   `B(E 1)`, and those maximising fleet `1`'s payoff are exactly `B(E 0)`. The Nash equilibria
   are the profiles with `E 0 = B(E 1)` and `E 1 = B(E 0)`.
4. For `r = P = 1`, `q = C = 1 / √27` and `K = √27`: `(1, 1)` is the unique Nash equilibrium;
   `H(2) = 2 √27 / 9`, within `0.005` of `1.15`; the efforts `E ≥ 0` with `H(E) = H(2)` are
   exactly `1 / 2` and `2`; the least effort `E ≥ 0` with `H(E) ≥ H(2)` is `2 / 4`, a quarter
   of the equilibrium total effort `2`; and each fleet's payoff at the efforts `(1 / 4, 1 / 4)`
   exceeds its payoff at `(1, 1)`.

Source: E. Sorouri, M. Eshaghi Gordji, R. Memarbashi, arXiv:1905.05823 (2019), Section 2,
published in Int. J. Nonlinear Anal. Appl. 11 (2020) 73–80, give the model and items 1–3, and in
the example find `(1, 1)` numerically, with the equal-harvest efforts `≈ 0.49` and `≈ 2.03`. The
uniqueness of `(1, 1)`, the exact efforts `1 / 2` and `2` (recomputed from their (2.3)), the least
effort and the comparison at `(1 / 4, 1 / 4)` are derived here. -/
theorem two_fleet_fishery_nash_equilibrium {r K q P C : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hq : 0 < q) (hP : 0 < P) (hC : 0 < C) :
    (∀ E : ℝ, 0 ≤ E →
      (∀ N : ℝ, r * N * (1 - N / K) - q * E * N ^ 2 =
        r * N * (1 - N / equilibriumStock r K q E)) ∧
      0 < equilibriumStock r K q E ∧
      r * equilibriumStock r K q E * (1 - equilibriumStock r K q E / K) -
        q * E * equilibriumStock r K q E ^ 2 = 0 ∧
      MathlibExt.Dynamics.EquilibriumStability.IsGloballyStable (IsSolution r K q E)
        (equilibriumStock r K q E) (Ioi 0) ∧
      sustainableHarvest r K q E = q * E * (r * K / (r + q * E * K)) ^ 2) ∧
    (∀ (E : Fin 2 → ℝ≥0) (j : Fin 2), (fisheryGame r K q P C).payoff j E =
      P * ((E j : ℝ) / ((E 0 : ℝ) + E 1) * sustainableHarvest r K q ((E 0 : ℝ) + E 1)) -
        C * E j) ∧
    (∀ e : ℝ, 0 ≤ e → e < r * (√(P / (q * C)) - 1 / (q * K)) →
      let A := r ^ 2 * P / (q * C)
      let β := r / (q * K) + e
      let s := √(β ^ 2 + A / 27)
      bestResponse r K q P C e = (A * (β + s)) ^ (1 / 3 : ℝ) - (A * (s - β)) ^ (1 / 3 : ℝ) - β ∧
        0 < bestResponse r K q P C e ∧
        ∀ x : ℝ, x ^ 3 + 3 * β * x ^ 2 + (3 * β ^ 2 + A) * x = A * β - β ^ 3 ↔
          x = bestResponse r K q P C e) ∧
    (∀ e : ℝ, r * (√(P / (q * C)) - 1 / (q * K)) ≤ e → bestResponse r K q P C e = 0) ∧
    (∀ (σ : Fin 2 → ℝ≥0) (t : ℝ≥0),
      ((fisheryGame r K q P C).IsBestResponse 0 σ t ↔
        (t : ℝ) = bestResponse r K q P C (σ 1)) ∧
      ((fisheryGame r K q P C).IsBestResponse 1 σ t ↔
        (t : ℝ) = bestResponse r K q P C (σ 0))) ∧
    (∀ σ : Fin 2 → ℝ≥0, (fisheryGame r K q P C).IsNash σ ↔
      (σ 0 : ℝ) = bestResponse r K q P C (σ 1) ∧ (σ 1 : ℝ) = bestResponse r K q P C (σ 0)) ∧
    (let G := fisheryGame 1 √27 (1 / √27) 1 (1 / √27)
     let H := sustainableHarvest 1 √27 (1 / √27)
     (∀ σ : Fin 2 → ℝ≥0, G.IsNash σ ↔ σ = fun _ => 1) ∧
       H 2 = 2 * √27 / 9 ∧ |H 2 - 1.15| < 0.005 ∧
       (∀ E : ℝ, 0 ≤ E → (H E = H 2 ↔ E = 1 / 2 ∨ E = 2)) ∧
       IsLeast {E : ℝ | 0 ≤ E ∧ H 2 ≤ H E} (2 / 4) ∧
       ∀ j : Fin 2, G.payoff j (fun _ => 1) < G.payoff j (fun _ => 1 / 4)) := by
  refine ⟨fun E hE => ⟨growth_eq_logistic hr hK hq.le hE, equilibriumStock_pos hr hK hq.le hE,
    ?_, isGloballyStable_equilibriumStock hr hK hq.le hE, rfl⟩,
    fun E j => payoff_eq_share hr hK hq E j, fun e he hlt => ?_,
    fun e hle => bestResponse_of_le hle,
    fun σ t => ⟨isBestResponse_zero_iff hr hK hq hP hC σ t,
      isBestResponse_one_iff hr hK hq hP hC σ t⟩,
    isNash_iff hr hK hq hP hC, ?_⟩
  · rw [growth_eq_logistic hr hK hq.le hE, div_self (equilibriumStock_pos hr hK hq.le hE).ne',
      sub_self, mul_zero]
  · dsimp only
    have hA : 0 < r ^ 2 * P / (q * C) := by positivity
    obtain ⟨hval, hroot, hpos⟩ := bestResponse_spec hr hK hq hP hC he hlt
    refine ⟨hval, hpos, fun x => ⟨fun h => eq_of_root hA ?_ hroot, ?_⟩⟩
    · linear_combination h
    · rintro rfl
      linear_combination hroot
  · dsimp only
    have hs := sqrt27_pos
    have hlo : (5.1525 : ℝ) < √27 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have hhi : √27 < 5.1975 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hH2 : sustainableHarvest 1 √27 (1 / √27) 2 = 2 * √27 / 9 := by
      rw [example_harvest 2 (by norm_num)]
      ring
    refine ⟨example_isNash_iff, hH2, ?_, fun E hE => ?_, ⟨⟨by norm_num, ?_⟩, fun E hE => ?_⟩,
      fun j => ?_⟩
    · rw [hH2, abs_sub_lt_iff]
      constructor <;> linarith
    · rw [example_harvest E hE, example_harvest 2 (by norm_num),
        div_eq_div_iff (by positivity) (by norm_num)]
      constructor
      · intro h
        have h' : √27 * ((2 * E - 1) * (E - 2)) = 0 := by linear_combination -h
        rcases mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hs.ne') with h1 | h1
        · left
          linarith
        · right
          linarith
      · rintro (rfl | rfl) <;> ring
    · rw [hH2, example_harvest _ (by norm_num)]
      exact le_of_eq (by ring)
    · obtain ⟨hE0, hle⟩ := hE
      rw [example_harvest _ hE0, hH2, div_le_div_iff₀ (by norm_num) (by positivity)] at hle
      by_contra! hlt
      have h1 : 0 < √27 * ((1 / 2 - E) * (2 - E)) := mul_pos hs (mul_pos (by linarith)
        (by linarith))
      nlinarith
    · rw [example_payoff, example_payoff]
      push_cast
      have h1 : √27 * (1 : ℝ) / (1 + 2 * 1) ^ 2 = √27 * (1 / 4) / (1 + 2 * (1 / 4)) ^ 2 := by
        ring
      have h2 : (1 / 4 : ℝ) / √27 < 1 / √27 := (div_lt_div_iff_of_pos_right hs).2 (by norm_num)
      linarith

end Domains.Biology.Ecology.TwoFleetFishery
