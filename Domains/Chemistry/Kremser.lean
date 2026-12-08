/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Ring.GeomSum
import Domains.Chemistry.Separations.CountercurrentBalance
import Mathlib.Topology.Algebra.Ring.Real


/-!
# Kremser equation for a dilute countercurrent absorber

For `N ≥ 1` equilibrium stages with constant positive carrier flows and a linear
equilibrium law of positive slope `m`, `kremserCoefficient N A` is
`(N : ℝ) / ((N : ℝ) + 1)` at absorption factor `A = 1` and
`(A ^ (N + 1) - A) / (A ^ (N + 1) - 1)` otherwise. `kremser_equation` proves the
absorbed flow equals this coefficient times the entering solute flow in general, so the
coefficient equals the absorbed fraction when the entering solute flow is positive,
shows every flow vanishes for zero entering flow, shows the coefficient lies in
`[0, 1]`, and shows `(N : ℝ) / ((N : ℝ) + 1)` is the punctured limit of the rational
expression at `A = 1`. The proof solves the geometric stage-to-stage recurrence for
the liquid compositions.

Source: L. Lamm and L. Jarboe, *Chemical Engineering Separations: A Handbook
for Students*, LibreTexts, §1.4, “Absorption and Stripping,” absorption factor
Equation 8.1 and operating line Equation 9.1.
https://eng.libretexts.org/Bookshelves/Chemical_Engineering/Chemical_Engineering_Separations%3A_A_Handbook_for_Students_(Lamm_and_Jarboe)/01%3A_Chapters/1.04%3A_Absorption_and_Stripping
-/

set_option autoImplicit false

namespace WantedExt.Chemistry.KremserWanted

open scoped Topology
open scoped BigOperators

/-- For a natural number of stages $N$ and a real absorption factor $A$, the Kremser transfer
coefficient is $N/(N+1)$ when $A=1$ and $(A^{N+1}-A)/(A^{N+1}-1)$ otherwise. In the latter branch, a
quotient with zero denominator is assigned the value zero. -/
public noncomputable def kremserCoefficient (N : ℕ) (A : ℝ) : ℝ :=
  if A = 1 then (N : ℝ) / ((N : ℝ) + 1)
  else (A ^ (N + 1) - A) / (A ^ (N + 1) - 1)

/-- With solute-free entering liquid, the outgoing liquid solute flow is the loss of
solute flow from the gas, by the external component balance for constant flows. -/
private theorem external_flow_balance (N : ℕ) (hN : 0 < N) (L V : ℝ)
    (hL : 0 < L) (hV : 0 < V) (x y : ℕ → ℝ) (hzero : x 0 = 0)
    (hstage : ∀ k < N, L * x k + V * y (k + 2) =
      L * x (k + 1) + V * y (k + 1)) :
    L * x N = V * y (N + 1) - V * y 1 := by
  have h := Domains.Chemistry.Separations.CountercurrentBalance.external_component_balance
    N hN (fun _ => L) (fun _ => V) x y (fun _ _ => hL) (fun _ _ => hV) hstage
  simp only [hzero, mul_zero, zero_add] at h
  linarith only [h]

/-- Adjacent liquid-composition differences grow by the absorption factor: with the
stage balance and the equilibrium law at stages `k + 1` and `k + 2`, the step from
`x (k + 1) - x k` to `x (k + 2) - x (k + 1)` multiplies by `L / (m * V)`. -/
private theorem stage_step (N : ℕ) (L V m : ℝ) (hV : 0 < V) (hm : 0 < m)
    (x y : ℕ → ℝ)
    (hstage : ∀ k < N, L * x k + V * y (k + 2) =
      L * x (k + 1) + V * y (k + 1))
    (heq : ∀ k < N, y (k + 1) = m * x (k + 1)) (k : ℕ) (hk : k + 1 < N) :
    x (k + 2) - x (k + 1) = (L / (m * V)) * (x (k + 1) - x k) := by
  have hVm : m * V ≠ 0 := ne_of_gt (mul_pos hm hV)
  have e1 := heq k (by omega)
  have e2 := heq (k + 1) hk
  have hkk : k + 1 + 1 = k + 2 := by omega
  rw [hkk] at e2
  have hs := hstage k (by omega)
  rw [e1, e2] at hs
  have hlin : L * (x (k + 1) - x k) = (m * V) * (x (k + 2) - x (k + 1)) := by
    linarith only [hs]
  rw [div_mul_eq_mul_div, eq_div_iff hVm]
  linarith only [hlin]

/-- The `k`-th liquid-composition difference is the absorption factor to the `k`-th
power times the first difference, by induction from `stage_step` with `x 0 = 0`. -/
private theorem stage_diff (N : ℕ) (L V m : ℝ) (hV : 0 < V) (hm : 0 < m)
    (x y : ℕ → ℝ) (hzero : x 0 = 0)
    (hstage : ∀ k < N, L * x k + V * y (k + 2) =
      L * x (k + 1) + V * y (k + 1))
    (heq : ∀ k < N, y (k + 1) = m * x (k + 1)) :
    ∀ k < N, x (k + 1) - x k = (L / (m * V)) ^ k * x 1 := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [hzero, sub_zero, pow_zero, one_mul]
  | succ k ih =>
    intro hk
    have hstep := stage_step N L V m hV hm x y hstage heq k hk
    have hkk : k + 1 + 1 = k + 2 := by omega
    rw [hkk, hstep, ih (by omega), pow_succ]
    ring

/-- Every liquid composition is the first one times the geometric sum of the
absorption factor, by summing the differences of `stage_diff` from `x 0 = 0`. -/
private theorem stage_solution (N : ℕ) (L V m : ℝ) (hV : 0 < V) (hm : 0 < m)
    (x y : ℕ → ℝ) (hzero : x 0 = 0)
    (hstage : ∀ k < N, L * x k + V * y (k + 2) =
      L * x (k + 1) + V * y (k + 1))
    (heq : ∀ k < N, y (k + 1) = m * x (k + 1)) :
    ∀ k ≤ N, x k = x 1 * ∑ i ∈ Finset.range k, (L / (m * V)) ^ i := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [hzero]
  | succ k ih =>
    intro hk
    have e1 := ih (by omega)
    have e2 := stage_diff N L V m hV hm x y hzero hstage heq k (by omega)
    have e3 : x (k + 1) = x k + (L / (m * V)) ^ k * x 1 := by
      linarith only [e2]
    rw [Finset.sum_range_succ, e3, e1]
    ring

/-- For positive `L`, `V` and `m`, the geometric sum `S` of `A = L / (m * V)`
satisfies `L * S = kremserCoefficient N A * (L * S + m * V)`: at `A = 1` both
sides agree after clearing `N + 1`, and for `A ≠ 1` the cleared equation follows
from the geometric sum identity `geom_sum_mul` with `L = A * (m * V)`. -/
private theorem kremser_algebra (N : ℕ) (L V m : ℝ)
    (hL : 0 < L) (hV : 0 < V) (hm : 0 < m) :
    L * (∑ i ∈ Finset.range N, (L / (m * V)) ^ i) =
      kremserCoefficient N (L / (m * V)) *
        (L * (∑ i ∈ Finset.range N, (L / (m * V)) ^ i) + m * V) := by
  have hVm : (0 : ℝ) < m * V := mul_pos hm hV
  have hVm0 : m * V ≠ 0 := ne_of_gt hVm
  have hLrel : L = (L / (m * V)) * (m * V) := (div_mul_cancel₀ L hVm0).symm
  by_cases hA1 : L / (m * V) = 1
  · have hS : (∑ i ∈ Finset.range N, (L / (m * V)) ^ i) = (N : ℝ) := by
      rw [hA1]
      simp
    have hLV : L = m * V := (div_eq_one_iff_eq hVm0).mp hA1
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith only [hN0]
    have hN10 : (N : ℝ) + 1 ≠ 0 := ne_of_gt hN1
    rw [hS]
    simp only [kremserCoefficient, ite_eq_left hA1]
    rw [hLV, div_mul_eq_mul_div, eq_div_iff hN10]
    ring
  · have hN1 : N + 1 ≠ 0 := by omega
    have hA : (0 : ℝ) < L / (m * V) := div_pos hL hVm
    have hQ : (L / (m * V)) ^ (N + 1) - 1 ≠ 0 := by
      have hpow : (L / (m * V)) ^ (N + 1) ≠ 1 := by
        rcases lt_or_gt_of_ne hA1 with hlt | hgt
        · have h := pow_lt_one₀ hA.le hlt hN1
          exact ne_of_lt h
        · have h := one_lt_pow₀ hgt hN1
          exact ne_of_gt h
      exact sub_ne_zero.mpr hpow
    have hgeom := geom_sum_mul (L / (m * V)) N
    simp only [kremserCoefficient, ite_eq_right hA1]
    rw [div_mul_eq_mul_div, eq_div_iff hQ, pow_succ]
    have hP : (L / (m * V)) ^ N * (L / (m * V)) - (L / (m * V))
        = (L / (m * V)) * ((L / (m * V)) ^ N - 1) := by ring
    have hQ' : (L / (m * V)) ^ N * (L / (m * V)) - 1
        = (L / (m * V)) * ((L / (m * V)) ^ N - 1) + ((L / (m * V)) - 1) := by
      ring
    have e1 : (L / (m * V)) * (∑ i ∈ Finset.range N, (L / (m * V)) ^ i) *
          ((L / (m * V)) - 1)
        = (L / (m * V)) * ((L / (m * V)) ^ N - 1) := by
      rw [← hgeom]
      ring
    have e4 : L * (∑ i ∈ Finset.range N, (L / (m * V)) ^ i) * ((L / (m * V)) - 1)
        = (L / (m * V)) * ((L / (m * V)) ^ N - 1) * (m * V) := by
      have e4a : L * (∑ i ∈ Finset.range N, (L / (m * V)) ^ i) *
            ((L / (m * V)) - 1)
          = (m * V) * ((L / (m * V)) *
            (∑ i ∈ Finset.range N, (L / (m * V)) ^ i) * ((L / (m * V)) - 1)) := by
        nth_rewrite 1 [hLrel]
        ring
      rw [e4a, e1]
      ring
    rw [hQ', hP, mul_add, e4]
    ring

/-- For a positive absorption factor, the Kremser coefficient lies in `[0, 1]`: at
`A = 1` this is `N / (N + 1)`, and for `A ≠ 1` numerator and denominator of the
rational expression share their sign while the numerator is closer to zero. -/
private theorem kremser_mem_Icc (N : ℕ) (A : ℝ) (hA : 0 < A) :
    kremserCoefficient N A ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc]
  by_cases hA1 : A = 1
  · have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith only [hN0]
    simp only [kremserCoefficient, ite_eq_left hA1]
    constructor
    · exact div_nonneg hN0 hN1.le
    · exact (div_le_one hN1).mpr (by linarith only [hN0])
  · simp only [kremserCoefficient, ite_eq_right hA1]
    have hN1 : N + 1 ≠ 0 := by omega
    rcases lt_or_gt_of_ne hA1 with hlt | hgt
    · have hAN1lt : A ^ (N + 1) < 1 := pow_lt_one₀ hA.le hlt hN1
      have hle : A ^ (N + 1) ≤ A := by
        have e : A ^ (N + 1) = A ^ N * A := pow_succ A N
        rw [e]
        have hAN : A ^ N ≤ 1 := pow_le_one₀ hA.le hlt.le
        have h := mul_le_mul_of_nonneg_right hAN hA.le
        rwa [one_mul] at h
      constructor
      · apply div_nonneg_of_nonpos
        · linarith only [hle]
        · linarith only [hAN1lt]
      · have hden : A ^ (N + 1) - 1 < 0 := by linarith only [hAN1lt]
        rw [div_le_one_of_neg hden]
        linarith only [hlt]
    · have hAN1gt : (1 : ℝ) < A ^ (N + 1) := one_lt_pow₀ hgt hN1
      have hge : A ≤ A ^ (N + 1) := by
        have e : A ^ (N + 1) = A ^ N * A := pow_succ A N
        rw [e]
        have hAN : (1 : ℝ) ≤ A ^ N := one_le_pow₀ hgt.le
        have h := mul_le_mul_of_nonneg_right hAN hA.le
        rwa [one_mul] at h
      constructor
      · apply div_nonneg
        · linarith only [hge]
        · linarith only [hAN1gt]
      · have hden : (0 : ℝ) < A ^ (N + 1) - 1 := by linarith only [hAN1gt]
        rw [div_le_one hden]
        linarith only [hgt]

/-- The value `N / (N + 1)` is the punctured limit at `A = 1` of the rational
expression: away from `1`, factoring both sides by `a - 1` through `geom_sum_mul`
rewrites it as a quotient of continuous geometric sums, whose value at `1` is the
claimed one with nonzero denominator. -/
private theorem kremser_limit (N : ℕ) :
    Filter.Tendsto (fun a : ℝ => (a ^ (N + 1) - a) / (a ^ (N + 1) - 1))
      (𝓝[≠] (1 : ℝ)) (𝓝 ((N : ℝ) / ((N : ℝ) + 1))) := by
  have hS1v : (∑ i ∈ Finset.range N, (1 : ℝ) ^ i) = (N : ℝ) := by simp
  have hS2v : (∑ i ∈ Finset.range (N + 1), (1 : ℝ) ^ i) = (N : ℝ) + 1 := by
    rw [Finset.sum_range_succ, hS1v]
    simp
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h : (0 : ℝ) < (N : ℝ) + 1 := by linarith only [hN0]
    exact ne_of_gt h
  have hden1 : (∑ i ∈ Finset.range (N + 1), (1 : ℝ) ^ i) ≠ 0 := by
    rw [hS2v]
    exact hN1
  have hS1 : Continuous (fun a : ℝ => ∑ i ∈ Finset.range N, a ^ i) :=
    continuous_finsetSum _ (fun i _ => continuous_pow i)
  have hS2 : Continuous (fun a : ℝ => ∑ i ∈ Finset.range (N + 1), a ^ i) :=
    continuous_finsetSum _ (fun i _ => continuous_pow i)
  have hnum : Continuous (fun a : ℝ => a * ∑ i ∈ Finset.range N, a ^ i) :=
    continuous_id.mul hS1
  have heq : (fun a : ℝ => a * (∑ i ∈ Finset.range N, a ^ i) /
      (∑ i ∈ Finset.range (N + 1), a ^ i)) =ᶠ[𝓝[≠] (1 : ℝ)]
      (fun a : ℝ => (a ^ (N + 1) - a) / (a ^ (N + 1) - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha
    have h1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
    have g1 := geom_sum_mul a N
    have g2 := geom_sum_mul a (N + 1)
    by_cases hS : (∑ i ∈ Finset.range (N + 1), a ^ i) = 0
    · have hden : a ^ (N + 1) - 1 = 0 := by rw [← g2, hS, zero_mul]
      rw [hS, hden]
      simp only [div_zero]
    · have hnum : a ^ (N + 1) - a
          = a * (∑ i ∈ Finset.range N, a ^ i) * (a - 1) := by
        have e : a ^ (N + 1) - a = a * (a ^ N - 1) := by rw [pow_succ]; ring
        rw [e, ← g1]
        ring
      have hden : a ^ (N + 1) - 1
          = (∑ i ∈ Finset.range (N + 1), a ^ i) * (a - 1) := g2.symm
      rw [hnum, hden]
      exact (mul_div_mul_right _ _ h1).symm
  have e1 : Filter.Tendsto (fun a : ℝ => a * ∑ i ∈ Finset.range N, a ^ i)
      (𝓝 (1 : ℝ)) (𝓝 ((N : ℝ))) := by
    have h : Filter.Tendsto (fun a : ℝ => a * ∑ i ∈ Finset.range N, a ^ i)
        (𝓝 (1 : ℝ)) (𝓝 ((fun a : ℝ => a * ∑ i ∈ Finset.range N, a ^ i) 1)) :=
      hnum.continuousAt
    have hv : (fun a : ℝ => a * ∑ i ∈ Finset.range N, a ^ i) 1 = (N : ℝ) := by
      simp
    rwa [hv] at h
  have e2 : Filter.Tendsto (fun a : ℝ => ∑ i ∈ Finset.range (N + 1), a ^ i)
      (𝓝 (1 : ℝ)) (𝓝 (((N : ℝ) + 1))) := by
    have h : Filter.Tendsto (fun a : ℝ => ∑ i ∈ Finset.range (N + 1), a ^ i)
        (𝓝 (1 : ℝ)) (𝓝 ((fun a : ℝ => ∑ i ∈ Finset.range (N + 1), a ^ i) 1)) :=
      hS2.continuousAt
    have hv : (fun a : ℝ => ∑ i ∈ Finset.range (N + 1), a ^ i) 1
        = (N : ℝ) + 1 := by
      simp
    rwa [hv] at h
  have hfull : Filter.Tendsto
      (fun a : ℝ => a * (∑ i ∈ Finset.range N, a ^ i) /
        (∑ i ∈ Finset.range (N + 1), a ^ i))
      (𝓝 (1 : ℝ)) (𝓝 ((N : ℝ) / ((N : ℝ) + 1))) := e1.div e2 hN1
  exact Filter.Tendsto.congr' heq (hfull.mono_left nhdsWithin_le_nhds)

/-- **Kremser equation for a dilute countercurrent absorber.** There are `N ≥ 1`
equilibrium stages, constant positive liquid and gas carrier flows `L` and `V`,
and a linear equilibrium law of positive slope `m`. Liquid enters at `x 0 = 0`,
gas enters at `y (N + 1)`, and the stages satisfy component balances.

For `A = L / (m * V)`, the absorbed solute flow is `kremserCoefficient N A`
times the entering gas solute flow. For positive entering solute flow, the absorbed
fraction is `(A^(N+1) - A) / (A^(N+1) - 1)` when `A ≠ 1`, and `N / (N+1)`
when `A = 1`. For zero entering solute flow, every liquid and gas solute flow
in the finite cascade is zero; the coefficient still describes linear transfer.
The coefficient belongs to `[0, 1]`, and `N / (N+1)` is the punctured limit
of the rational expression at `A = 1`.

Source: L. Lamm and L. Jarboe, *Chemical Engineering Separations: A Handbook
for Students*, LibreTexts, §1.4, “Absorption and Stripping,” absorption factor
Equation 8.1 and operating line Equation 9.1.
https://eng.libretexts.org/Bookshelves/Chemical_Engineering/Chemical_Engineering_Separations%3A_A_Handbook_for_Students_(Lamm_and_Jarboe)/01%3A_Chapters/1.04%3A_Absorption_and_Stripping -/
public theorem kremser_equation (N : ℕ) (hN : 0 < N) (L V m : ℝ)
    (hL : 0 < L) (hV : 0 < V) (hm : 0 < m) (x y : ℕ → ℝ)
    (hzero : x 0 = 0)
    (hstage : ∀ k < N, L * x k + V * y (k + 2) =
      L * x (k + 1) + V * y (k + 1))
    (heq : ∀ k < N, y (k + 1) = m * x (k + 1)) :
    let A := L / (m * V)
    let qIn := V * y (N + 1)
    L * x N = kremserCoefficient N A * qIn ∧
    (0 < qIn →
      (A ≠ 1 → L * x N / qIn = (A ^ (N + 1) - A) / (A ^ (N + 1) - 1)) ∧
      (A = 1 → L * x N / qIn = (N : ℝ) / ((N : ℝ) + 1))) ∧
    (qIn = 0 →
      (∀ k ≤ N, L * x k = 0) ∧ (∀ k ≤ N, V * y (k + 1) = 0)) ∧
    kremserCoefficient N A ∈ Set.Icc (0 : ℝ) 1 ∧
    Filter.Tendsto (fun a : ℝ => (a ^ (N + 1) - a) / (a ^ (N + 1) - 1))
      (𝓝[≠] (1 : ℝ)) (𝓝 ((N : ℝ) / ((N : ℝ) + 1))) := by
  intro A qIn
  have hVm : (0 : ℝ) < m * V := mul_pos hm hV
  have hA : (0 : ℝ) < A := div_pos hL hVm
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hbal := external_flow_balance N hN L V hL hV x y hzero hstage
  have hy1 : y 1 = m * x 1 := heq 0 hN
  have hsolN := stage_solution N L V m hV hm x y hzero hstage heq N le_rfl
  have halg := kremser_algebra N L V m hL hV hm
  have hSNpos : 0 < ∑ i ∈ Finset.range N, (L / (m * V)) ^ i :=
    geom_sum_pos hA.le hN.ne'
  have hSN0 : (∑ i ∈ Finset.range N, (L / (m * V)) ^ i) ≠ 0 := ne_of_gt hSNpos
  have h1 : L * x N = kremserCoefficient N A * qIn := by
    change L * x N = kremserCoefficient N (L / (m * V)) * (V * y (N + 1))
    have hq : V * y (N + 1)
        = x 1 * (L * (∑ i ∈ Finset.range N, (L / (m * V)) ^ i) + m * V) := by
      have h := hbal
      rw [hsolN, hy1] at h
      have e : V * y (N + 1)
          = L * (x 1 * (∑ i ∈ Finset.range N, (L / (m * V)) ^ i)) +
            V * (m * x 1) := by
        linarith only [h]
      rw [e]
      ring
    have hLx : L * x N
        = x 1 * (L * (∑ i ∈ Finset.range N, (L / (m * V)) ^ i)) := by
      rw [hsolN]
      ring
    rw [hLx, hq]
    nth_rewrite 1 [halg]
    ring
  have h2 : (0 < qIn →
      (A ≠ 1 → L * x N / qIn = (A ^ (N + 1) - A) / (A ^ (N + 1) - 1)) ∧
      (A = 1 → L * x N / qIn = (N : ℝ) / ((N : ℝ) + 1))) := by
    change (0 < V * y (N + 1) →
      ((L / (m * V)) ≠ 1 →
        L * x N / (V * y (N + 1)) =
          ((L / (m * V)) ^ (N + 1) - (L / (m * V))) /
            ((L / (m * V)) ^ (N + 1) - 1)) ∧
      ((L / (m * V)) = 1 →
        L * x N / (V * y (N + 1)) = (N : ℝ) / ((N : ℝ) + 1)))
    intro hq
    have hq0 : V * y (N + 1) ≠ 0 := ne_of_gt hq
    have hratio : L * x N / (V * y (N + 1))
        = kremserCoefficient N (L / (m * V)) := by
      have h1e : L * x N
          = kremserCoefficient N (L / (m * V)) * (V * y (N + 1)) := h1
      rw [h1e, mul_div_cancel_right₀ _ hq0]
    constructor
    · intro hA1
      rw [hratio]
      simp only [kremserCoefficient, ite_eq_right hA1]
    · intro hA1
      rw [hratio]
      simp only [kremserCoefficient, ite_eq_left hA1]
  have h3 : (qIn = 0 →
      (∀ k ≤ N, L * x k = 0) ∧ (∀ k ≤ N, V * y (k + 1) = 0)) := by
    change (V * y (N + 1) = 0 →
      (∀ k ≤ N, L * x k = 0) ∧ (∀ k ≤ N, V * y (k + 1) = 0))
    intro hq0
    have hxN0 : x N = 0 := by
      have hLxN : L * x N = 0 := by
        have h1e : L * x N
            = kremserCoefficient N (L / (m * V)) * (V * y (N + 1)) := h1
        rw [h1e, hq0, mul_zero]
      exact (mul_eq_zero.mp hLxN).resolve_left hL0
    have hx10 : x 1 = 0 := by
      have h := hsolN
      rw [hxN0] at h
      have h' : x 1 * (∑ i ∈ Finset.range N, (L / (m * V)) ^ i) = 0 := h.symm
      exact (mul_eq_zero.mp h').resolve_right hSN0
    have hxall : ∀ k ≤ N, x k = 0 := by
      intro k hk
      have h := stage_solution N L V m hV hm x y hzero hstage heq k hk
      rw [hx10, zero_mul] at h
      exact h
    constructor
    · intro k hk
      rw [hxall k hk, mul_zero]
    · intro k hk
      by_cases hkk : k < N
      · have e1 := heq k hkk
        have e2 : x (k + 1) = 0 := hxall (k + 1) (by omega)
        rw [e1, e2, mul_zero, mul_zero]
      · have eN : k = N := le_antisymm hk (le_of_not_gt hkk)
        rw [eN]
        exact hq0
  have h4 : kremserCoefficient N A ∈ Set.Icc (0 : ℝ) 1 :=
    kremser_mem_Icc N _ hA
  have h5 : Filter.Tendsto (fun a : ℝ => (a ^ (N + 1) - a) / (a ^ (N + 1) - 1))
      (𝓝[≠] (1 : ℝ)) (𝓝 ((N : ℝ) / ((N : ℝ) + 1))) :=
    kremser_limit N
  exact ⟨h1, h2, h3, h4, h5⟩

end WantedExt.Chemistry.KremserWanted
