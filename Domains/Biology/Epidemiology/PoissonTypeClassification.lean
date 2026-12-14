/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PoissonTypeDegreeDistributions
public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocals
import MathlibExt.Probability.BranchingProcess.FractionalLinearBounds
import MathlibExt.Probability.Percolation.TreePercolation
import Domains.Biology.PopulationGenetics.Haldane
import Domains.Biology.Epidemiology.Superspreading
import Mathlib.Tactic

@[expose] public section

namespace WantedExt.Biology.PoissonTypeDegreeDistributionsWanted

open MeasureTheory ProbabilityTheory MathlibExt.Probability

/-- The PGF `ψ = pgf id ν` and its derivative `ψ'` within `[0,1]` are differentiable on `[0,1]`,
and `ψ''(u) * ψ(u) / ψ'(u) ^ 2 = κ` for every `u ∈ [0,1]`, where `ψ'` and `ψ''` are derivatives
within `[0,1]` and the division is real division (so the quotient is `0` where `ψ'(u) = 0`).
Differentiability records the existence of the derivatives appearing in the ratio. -/
def HasConstantDegreeRatio (ν : Measure ℕ) (κ : ℝ) : Prop :=
  DifferentiableOn ℝ (pgf id ν) (Set.Icc (0 : ℝ) 1) ∧
    DifferentiableOn ℝ (derivWithin (pgf id ν) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (derivWithin (pgf id ν) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) u *
          pgf id ν u / (derivWithin (pgf id ν) (Set.Icc (0 : ℝ) 1) u) ^ 2 = κ

open Set Filter Topology
open MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocalsWanted

private abbrev I := Icc (0 : ℝ) 1
private noncomputable abbrev a (ν : Measure ℕ) (k : ℕ) := ν.real {k}

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

private lemma a_le (k : ℕ) : a ν k ≤ 1 := by
  simp [a]

private lemma pgf_sum {x : ℝ} (hx : |x| ≤ 1) :
    pgf id ν x = ∑' k, a ν k * x ^ k := by
  simpa [a, mul_comm] using pgf_eq_tsum id ν measurable_id hx

private lemma mass_summable {x : ℝ} (hx : |x| < 1) : Summable (fun k => a ν k * x ^ k) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (measureReal_nonneg : 0 ≤ a ν k), abs_pow]
  exact mul_le_of_le_one_left (by positivity) (a_le k)

private lemma pgf_ext {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h : ∀ x ∈ Ioc (0 : ℝ) 1, pgf id ν x = pgf id μ x) : ν = μ := by
  have H := coeff_eq_of_tsum_eq_on_inv_nat_add_two (a ν) (a μ)
    (fun _ hx => mass_summable hx) (fun _ hx => mass_summable hx) (fun n => by
      have h₀ : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have h₁ : 1 / ((n : ℝ) + 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hb : |1 / ((n : ℝ) + 2)| ≤ 1 := by rwa [abs_of_pos h₀]
      rw [← pgf_sum hb, ← pgf_sum hb]; exact h _ ⟨h₀, h₁⟩)
  exact Measure.ext_of_singleton fun k => (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (measure_ne_top _ _)).mp (H k)

private lemma pgf_pos {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : 0 < pgf id ν x := by
  change 0 < ∫ k : ℕ, x ^ k ∂ν
  have hb : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2
  apply (integral_pos_iff_support_of_nonneg (fun k => pow_nonneg hx.1.le k)
    (integrable_pow_of_abs_le_one (X := id) measurable_id hb)).mpr
  simp [Function.support, (pow_pos hx.1 _).ne']

-- Integrate the transformed differential equation on [x, 1], where the PGF never vanishes.
private lemma affine_power {α κ : ℝ} (h : PoissonType ν α κ) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : (pgf id ν x) ^ (1 - κ) = 1 - α * (1 - κ) * (1 - x) := by
  let g := pgf id ν
  by_cases e : x = 1
  · simp [e]
  have h' (z : ℝ) (hz : z ∈ Icc x 1) :
      HasDerivWithinAt (fun t => (g t) ^ (1 - κ)) (α * (1 - κ)) (Icc x 1) z := by
    have hg := pgf_pos (ν := ν) (show z ∈ Ioc (0 : ℝ) 1 from ⟨hx.1.trans_le hz.1, hz.2⟩)
    apply ((h z ⟨hx.1.le.trans hz.1, hz.2⟩).mono (Icc_subset_Icc_left hx.1.le)).rpow_const
      (p := 1 - κ) (Or.inl hg.ne') |>.congr_deriv
    have cancel : (pgf id ν z) ^ κ * (pgf id ν z) ^ (-κ) = 1 := by
      rw [← Real.rpow_add hg]; simp
    rw [show 1 - κ - 1 = -κ by ring]
    linear_combination α * (1 - κ) * cancel
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => α * (1 - κ))
    (lt_of_le_of_ne hx.2 e) (fun z hz => (h' z hz).continuousWithinAt)
    (fun z hz => (h' z ⟨hz.1.le, hz.2.le⟩).hasDerivAt (Icc_mem_nhds hz.1 hz.2))
  dsimp [g] at he
  rw [pgf_one, Real.one_rpow, eq_div_iff (by linarith [lt_of_le_of_ne hx.2 e])] at he
  linarith

private lemma log_pgf {α : ℝ} (h : PoissonType ν α 1) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : pgf id ν x = Real.exp (α * (x - 1)) := by
  by_cases e : x = 1
  · simp [e]
  have h' (z : ℝ) (hz : z ∈ Icc x 1) :
      HasDerivWithinAt (fun t => Real.log (pgf id ν t)) α (Icc x 1) z := by
    have hp := (pgf_pos (ν := ν) (show z ∈ Ioc (0 : ℝ) 1 from ⟨hx.1.trans_le hz.1, hz.2⟩)).ne'
    apply (((h z ⟨hx.1.le.trans hz.1, hz.2⟩).mono (Icc_subset_Icc_left hx.1.le)).log hp).congr_deriv
    simp [hp]
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => α)
    (lt_of_le_of_ne hx.2 e) (fun z hz => (h' z hz).continuousWithinAt)
    (fun z hz => (h' z ⟨hz.1.le, hz.2.le⟩).hasDerivAt (Icc_mem_nhds hz.1 hz.2))
  rw [pgf_one, Real.log_one, eq_div_iff (by linarith [lt_of_le_of_ne hx.2 e])] at he
  rw [← Real.exp_log (pgf_pos hx)]; congr 1; linarith

-- The coefficient of degree k in the derivative, and in x times the derivative.
private noncomputable abbrev b (ν : Measure ℕ) (k : ℕ) : ℝ := a ν (k + 1) * (k + 1)
private noncomputable abbrev c (ν : Measure ℕ) (k : ℕ) : ℝ := a ν k * k

private lemma weighted_series {x : ℝ} (hx : |x| < 1) :
    Summable (fun k => b ν k * x ^ k) ∧ Summable (fun k => c ν k * x ^ k) := by
  have hr : ‖|x|‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have h' := h.add (summable_geometric_of_lt_one (abs_nonneg x) hx)
  constructor
  · apply Summable.of_norm_bounded h'
    intro k
    simp only [b, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (measureReal_nonneg),
      abs_of_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity)]
    calc a ν (k + 1) * (k + 1) * |x|^k ≤ 1 * (k + 1) * |x|^k := by gcongr; apply a_le
      _ = _ := by simp; ring
  · apply Summable.of_norm_bounded h
    intro k
    simp only [c, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (measureReal_nonneg),
      abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
    gcongr; exact mul_le_of_le_one_left (Nat.cast_nonneg _) (a_le _)

private lemma slope_series {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (pgf id ν) (∑' k, b ν k * x ^ k) x := by
  apply (GaltonWatson.hasDerivAt_pgf ν hx).congr_deriv
  let t (k : ℕ) := a ν k * ((k : ℝ) * x ^ (k - 1))
  have tail (k : ℕ) : t (k + 1) = b ν k * x ^ k := by simp [t, b, mul_assoc]
  have ht : Summable t := (summable_nat_add_iff 1).mp (by
    simpa only [tail] using (weighted_series (ν := ν) hx).1)
  change ∑' k, t k = _
  rw [ht.tsum_eq_zero_add]; simp [tail, t]

-- Multiply the ODE by the affine power of the PGF. Comparing convergent series on
-- positive reciprocals gives an identity for the masses without differentiating at 1.
private lemma recurrence {α κ : ℝ} (h : PoissonType ν α κ) (k : ℕ) :
    let p := α * (1 - κ)
    (1 - p) * b ν k = (α - p * k) * a ν k := by
  let p := α * (1 - κ)
  let A (i : ℕ) := (1 - p) * b ν i + p * c ν i
  let B (i : ℕ) := α * a ν i
  have sA {x : ℝ} (hx : |x| < 1) : Summable (fun i => A i * x ^ i) := by
    simpa only [A, add_mul, mul_assoc] using
      (((weighted_series (ν := ν) hx).1.mul_left (1 - p)).add
        ((weighted_series (ν := ν) hx).2.mul_left p))
  have sB {x : ℝ} (hx : |x| < 1) : Summable (fun i => B i * x ^ i) := by
    simpa only [B, mul_assoc] using (mass_summable (ν := ν) hx).mul_left α
  have eqs (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : (∑' i, A i * x ^ i) = ∑' i, B i * x ^ i := by
    have hr : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    have hf := ((h x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).unique
      (slope_series hr)
    have hxg := pgf_pos (ν := ν) ⟨hx.1, hx.2.le⟩
    have aff := affine_power h ⟨hx.1, hx.2.le⟩
    have sc := (weighted_series (ν := ν) hr).2.tsum_eq_zero_add
    have C : (∑' i, c ν i * x ^ i) = x * ∑' i, b ν i * x ^ i := by
      rw [sc, ← tsum_mul_left]; simp only [c, Nat.cast_zero, mul_zero, pow_zero, mul_one, zero_add]
      apply tsum_congr; intro i; simp [b, pow_succ]; ring
    have split := (((weighted_series (ν := ν) hr).1.hasSum.mul_left (1 - p)).add
      ((weighted_series (ν := ν) hr).2.hasSum.mul_left p)).tsum_eq
    have expand (i : ℕ) : A i * x ^ i = (1 - p) * (b ν i * x ^ i) + p * (c ν i * x ^ i) := by
      unfold A
      ring
    simp_rw [expand]
    rw [split, C, ← hf]
    simp only [B, mul_assoc, tsum_mul_left, ← pgf_sum hr.le]
    have product : (pgf id ν x) ^ (1 - κ) * (pgf id ν x) ^ κ = pgf id ν x := by
      rw [← Real.rpow_add hxg]; simp
    change (pgf id ν x) ^ (1 - κ) = 1 - p * (1 - x) at aff
    rw [aff] at product
    linear_combination α * product
  have E := coeff_eq_of_tsum_eq_on_inv_nat_add_two A B (fun _ => sA) (fun _ => sB)
    (fun n => eqs _ ⟨by positivity, (div_lt_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩) k
  change (1 - p) * b ν k = _
  dsimp only [A, B, c] at E
  linear_combination E

private lemma ode_unique {μ : Measure ℕ} [IsProbabilityMeasure μ] {α κ : ℝ}
    (hν : PoissonType ν α κ) (hμ : PoissonType μ α κ) : ν = μ := by
  apply pgf_ext; intro x hx
  by_cases e : κ = 1
  · subst κ; rw [log_pgf hν hx, log_pgf hμ hx]
  · have E := (affine_power hν hx).trans (affine_power hμ hx).symm
    have hq : 1 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm e)
    have H := congrArg (fun z : ℝ => z ^ (1 - κ)⁻¹) E
    simpa only [← Real.rpow_mul (pgf_pos (ν := ν) hx).le, ← Real.rpow_mul (pgf_pos (ν := μ) hx).le,
      mul_inv_cancel₀ hq, Real.rpow_one] using H

private lemma binomial_parameters {α κ : ℝ} (hα : 0 < α) (hk : κ < 1)
    (h : PoissonType ν α κ) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) = 1 / (1 - κ) ∧ α * (1 - κ) ≤ 1 := by
  classical
  let p := α * (1 - κ)
  have hp : 0 < p := mul_pos hα (sub_pos.mpr hk)
  have hp1 : p ≤ 1 := by
    by_contra! hh
    have hx : (p - 1) / (2 * p) ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
    have E := (affine_power h hx).symm.trans_gt (Real.rpow_pos_of_pos (pgf_pos hx) _)
    change 0 < 1 - p * (1 - (p - 1) / (2 * p)) at E
    field_simp at E
    nlinarith
  have any : ∃ k : ℕ, 0 < a ν k := by
    by_contra! allz
    have z (k : ℕ) : a ν k = 0 := le_antisymm (allz k) measureReal_nonneg
    have H := pgf_sum (ν := ν) (x := 1) (by norm_num)
    simp [z] at H
  -- The left side of the recurrence is nonnegative even at p = 1. A positive
  -- mass at k therefore forces α − pk ≥ 0.
  have bound (k : ℕ) (hpos : 0 < a ν k) : (k : ℝ) ≤ α / p := by
    have H := recurrence h k
    change (1 - p) * b ν k = (α - p * k) * a ν k at H
    have hn : 0 ≤ b ν k := mul_nonneg measureReal_nonneg (by positivity)
    have H' := (mul_nonneg (sub_nonneg.mpr hp1) hn).trans_eq H
    have := nonneg_of_mul_nonneg_left H' hpos
    exact (le_div_iff₀ hp).mpr (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt (α / p)
  have bd (k : ℕ) (hk : 0 < a ν k) : k ≤ M := by exact_mod_cast (bound k hk).trans hM.le
  obtain ⟨i, hi⟩ := any
  let n := Nat.findGreatest (fun k => 0 < a ν k) M
  have hn : 0 < a ν n := Nat.findGreatest_spec (P := fun k => 0 < a ν k) (bd i hi) hi
  have hz : a ν (n + 1) = 0 := by
    apply le_antisymm _ measureReal_nonneg; by_contra! e
    have H : n + 1 ≤ n := Nat.le_findGreatest (P := fun k => 0 < a ν k) (bd _ e) e
    omega
  have eq := recurrence h n
  change (1 - p) * (a ν (n + 1) * (n + 1)) = (α - p * n) * a ν n at eq
  rw [hz, zero_mul, mul_zero, eq_comm, mul_eq_zero] at eq
  have top := eq.resolve_right hn.ne'
  change α - α * (1 - κ) * n = 0 at top
  have id : (1 - κ) * (n : ℝ) = 1 := by
    have E : α * ((1 - κ) * n - 1) = 0 := by linarith only [top]
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left hα.ne')
  refine ⟨n, Nat.pos_of_ne_zero (fun e => by simp [e] at id),
    (eq_div_iff (sub_pos.mpr hk).ne').mpr (by linarith), hp1⟩

open StatMech.Percolation
open MathlibExt.Biology.PopulationGenetics.Haldane
open MathlibExt.Biology.Epidemiology.Superspreading

private lemma ode_binomial {α κ : ℝ} {n : ℕ} (hn : 0 < n) (p : unitInterval)
    (hκ : κ = ((n : ℝ) - 1) / n) (hp : (p : ℝ) = α * (1 - κ)) : PoissonType (binomial n p) α κ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have fac : (n : ℝ) * κ = (n : ℝ) - 1 := by rw [hκ]; field_simp
  have mean : (n : ℝ) * (p : ℝ) = α := by rw [hp]; linear_combination -α * fac
  intro x hx
  let u := 1 - (p : ℝ) + (p : ℝ) * x
  have hu : 0 ≤ u := add_nonneg (sub_nonneg.mpr p.property.2) (mul_nonneg p.property.1 hx.1)
  have poweq : (u ^ n) ^ κ = u ^ (n - 1) := by
    rw [← Real.rpow_natCast u n, ← Real.rpow_mul hu, fac, ← Real.rpow_natCast u (n - 1),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [funext (pgf_binomial_eq_treeGF n p)]
  have hd := (((hasDerivAt_id x).const_mul (p : ℝ)).const_add (1 - (p : ℝ))).pow n
  apply hd.hasDerivWithinAt.congr_deriv
  change (n : ℝ) * u ^ (n - 1) * ((p : ℝ) * 1) = α * (u ^ n) ^ κ
  rw [poweq]; linear_combination u ^ (n - 1) * mean

private lemma ode_poisson {α : ℝ} (hα : 0 < α) : PoissonType (poissonMeasure ⟨α, hα.le⟩) α 1 := by
  let r : NNReal := ⟨α, hα.le⟩
  intro x hx
  change HasDerivWithinAt (pgf id (poissonMeasure r)) _ I x
  rw [funext (pgf_poissonMeasure r), Real.rpow_one]
  exact ((((hasDerivAt_id x).sub_const 1).const_mul α).exp).hasDerivWithinAt.congr_deriv (by
    change Real.exp (α * (x - 1)) * (α * 1) = α * Real.exp (α * (x - 1)); ring)

private lemma ode_nb {α κ : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 < r)
    (hrκ : κ = (r + 1) / r) : PoissonType (negBinomialMeasure r α) α κ := by
  intro x hx
  have E (t : ℝ) (ht : t ∈ I) : pgf id (negBinomialMeasure r α) t = nbPgf α r t :=
    pgf_nbOffspring hr hα.le ht
  rw [E x hx]
  apply HasDerivWithinAt.congr_of_mem _ E hx
  let u := 1 + α / r * (1 - x)
  have hu : 0 < u := by
    change 0 < 1 + _
    have := mul_nonneg (div_pos hα hr).le (sub_nonneg.mpr hx.2)
    linarith
  have fac : (-r) * κ = -r - 1 := by rw [hrκ]; field_simp; ring
  have hp : (u ^ (-r)) ^ κ = u ^ (-r - 1) := by rw [← Real.rpow_mul hu.le, fac]
  apply (((((hasDerivAt_id x).const_sub 1).const_mul (α / r)).const_add 1).rpow_const (p := -r)
    (Or.inl hu.ne')).hasDerivWithinAt.congr_deriv
  change (α / r * (-1)) * (-r) * u ^ (-r - 1) = α * (u ^ (-r)) ^ κ
  rw [hp]; field_simp

private lemma ratio_iff {κ : ℝ} (h₀ : 0 < pgf id ν 0)
    (h₁ : 0 < derivWithin (pgf id ν) I 0) :
    (∃ α : ℝ, 0 < α ∧ PoissonType ν α κ) ↔ HasConstantDegreeRatio ν κ := by
  let G := pgf id ν
  let D := derivWithin G I
  have ud : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hp (x : ℝ) (hx : x ∈ I) : 0 < G x := by
    rcases hx.1.eq_or_lt with e | e
    · simpa only [← e] using h₀
    · exact pgf_pos ⟨e, hx.2⟩
  have cancel (x : ℝ) (hx : x ∈ I) : (G x) ^ (-κ) * (G x) ^ κ = 1 := by
    rw [← Real.rpow_add (hp x hx)]; simp
  constructor
  · rintro ⟨α, hα, h⟩
    have slope (x : ℝ) (hx : x ∈ I) : D x = α * (G x) ^ κ := (h x hx).derivWithin (ud x hx)
    have second (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt D
        (α * ((α * (G x) ^ κ) * κ * (G x) ^ (κ - 1))) I x :=
      ((((h x hx).rpow_const (Or.inl (hp x hx).ne')).const_mul α).congr_of_mem slope hx)
    refine ⟨fun x hx => (h x hx).differentiableWithinAt,
      fun x hx => (second x hx).differentiableWithinAt, fun x hx => ?_⟩
    change derivWithin D I x * G x / (D x) ^ 2 = κ
    rw [(second x hx).derivWithin (ud x hx), slope x hx, Real.rpow_sub (hp x hx), Real.rpow_one]
    field_simp [(hp x hx).ne', hα.ne', (Real.rpow_pos_of_pos (hp x hx) κ).ne']
  · rintro ⟨hg, hd, ratio⟩
    have slope0 : D 0 = a ν 1 := by
      have e := (slope_series (ν := ν) (x := 0) (by norm_num)).hasDerivWithinAt.derivWithin
        (ud 0 ⟨le_rfl, zero_le_one⟩)
      simpa [D, G, b, zero_pow_eq] using e
    -- Every summand in the derivative series is nonnegative. Its constant term is
    -- the mass at one, positive by the initial slope hypothesis.
    have lower (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : a ν 1 ≤ D x := by
      have hr : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
      rw [show D x = _ from (slope_series (ν := ν) hr).hasDerivWithinAt.derivWithin
        (ud x ⟨hx.1.le, hx.2.le⟩)]
      have v := (weighted_series (ν := ν) hr).1.le_tsum 0 (fun k _ =>
        mul_nonneg (mul_nonneg measureReal_nonneg (by positivity)) (pow_nonneg hx.1.le k))
      simpa [b] using v
    have both : EqOn (fun x => max (a ν 1) (D x)) D I :=
      (show EqOn (fun x => max (a ν 1) (D x)) D (Ioo (0 : ℝ) 1) from
        fun x hx => max_eq_right (lower x hx)).of_subset_closure
          (ContinuousOn.sup continuousOn_const (show ContinuousOn D I from hd.continuousOn))
          hd.continuousOn Ioo_subset_Icc_self
          (by rw [closure_Ioo zero_ne_one])
    have dp (x : ℝ) (hx : x ∈ I) : 0 < D x := by
      have le := ((max_eq_right_iff).mp (both hx))
      exact (slope0 ▸ h₁ : 0 < a ν 1) |>.trans_le le
    -- The ratio identity says that D / G^κ is constant, including at the endpoints.
    let F (x : ℝ) := D x * (G x) ^ (-κ)
    have flat (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt F 0 I x := by
      have dd := (hd x hx).hasDerivWithinAt
      have dg := (hg x hx).hasDerivWithinAt
      have rat := ratio x hx
      change derivWithin D I x * G x / (D x) ^ 2 = κ at rat
      rw [div_eq_iff (pow_ne_zero 2 (dp x hx).ne')] at rat
      apply (dd.mul (dg.rpow_const (p := -κ) (Or.inl (hp x hx).ne'))).congr_deriv
      change derivWithin D I x * G x ^ (-κ) + D x * (D x * (-κ) * G x ^ (-κ - 1)) = 0
      rw [Real.rpow_sub (hp x hx), Real.rpow_one]
      field_simp [(hp x hx).ne']; linear_combination (G x) ^ (-κ) * rat
    have zI : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    have const (x : ℝ) (hx : x ∈ I) : F x = F 0 := by
      apply (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun z hz => (flat z hz).differentiableWithinAt) _ hx zI
      intro z hz; rw [(flat z hz).hasFDerivWithinAt.fderivWithin (ud z hz)]; simp
    refine ⟨F 0, mul_pos h₁ (Real.rpow_pos_of_pos h₀ _), fun x hx => ?_⟩
    apply (hg x hx).hasDerivWithinAt.congr_deriv
    change D x = F 0 * (G x) ^ κ
    rw [← const x hx]; dsimp only [F]; rw [mul_assoc, cancel x hx, mul_one]

/-- **Poisson-type degree distributions.** For a probability law `ν` on `ℕ`, write
`ψ(u) = pgf id ν u = ∑' k, u^k * ν.real {k}` on `[0,1]`; in particular, `ψ(1) = 1`.
For `α > 0` and `κ ≥ 0`, the equation `ψ' = α ψ^κ` holds exactly for the following laws:
binomial with positive integer `n = 1 / (1 - κ)` and `p = α (1 - κ) ≤ 1` when `κ < 1`;
Poisson of rate `α` when `κ = 1`; and negative binomial with real shape `r = 1 / (κ - 1)`
and `p = α (κ - 1) / (α (κ - 1) + 1)` when `κ > 1`.
Here `p` is the failure-probability convention, so the canonical shape/mean measure is
`negBinomialMeasure r (r * p / (1 - p))`. The endpoint `κ = 0` gives `Bin(1, α)` and
`ψ(u) = 1 - α + α u`.

When `ψ(0) > 0` and `ψ'(0) > 0`, existence of a positive `α` solving the same equation is
equivalent to `ψ'' ψ / (ψ')² = κ` throughout `[0,1]`. The constants are `(n - 1) / n`, `1`,
and `(r + 1) / r` for the three families. All endpoint derivatives are taken within `[0,1]`;
no convergence outside the PGF's interval is assumed.

The affine identity for `ψ^(1−κ)` converts the differential equation to a recurrence for
successive masses. In the subunit case positivity forces bounded support; the largest
positive atom forces `1/(1−κ)` to be an integer. This also covers a binomial law supported
only at its right endpoint. The ratio equivalence uses derivatives within the closed interval.

Source: I. Z. Kiss, E. Kenah and G. A. Rempała, "Necessary and sufficient conditions for exact
closures of epidemic equations on configuration model networks", Journal of Mathematical Biology
(2023), Eqs. (17)–(23), Table 1 and Theorem 1, https://doi.org/10.1007/s00285-023-01967-9.
The source states Eq. (19) for `α > 0` and `κ > 0` only; the `κ = 0` case is the Bernoulli
endpoint of this characterization. -/
theorem poissonType_characterization (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (∀ (α κ : ℝ) (hα : 0 < α), 0 ≤ κ →
      (PoissonType ν α κ ↔
        (∃ (n : ℕ) (p : unitInterval),
          0 < n ∧ κ < 1 ∧ (n : ℝ) = 1 / (1 - κ) ∧
            (p : ℝ) = α * (1 - κ) ∧ κ = ((n : ℝ) - 1) / n ∧ ν = binomial n p) ∨
        (κ = 1 ∧ ν = poissonMeasure ⟨α, hα.le⟩) ∨
        (∃ r p : ℝ,
          1 < κ ∧ 0 < r ∧ 0 < p ∧ p < 1 ∧ r = 1 / (κ - 1) ∧
            p = α * (κ - 1) / (α * (κ - 1) + 1) ∧ κ = (r + 1) / r ∧
            ν = negBinomialMeasure r (r * p / (1 - p))))) ∧
    (∀ α : ℝ, 0 < α → PoissonType ν α 0 →
      ∃ p : unitInterval, (p : ℝ) = α ∧ ν = binomial 1 p ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1, pgf id ν u = 1 - α + α * u) ∧
    (0 < pgf id ν 0 → 0 < derivWithin (pgf id ν) (Set.Icc (0 : ℝ) 1) 0 →
      ∀ κ : ℝ, 0 ≤ κ →
        ((∃ α : ℝ, 0 < α ∧ PoissonType ν α κ) ↔ HasConstantDegreeRatio ν κ)) := by
  have nbpar {α κ : ℝ} (hα : 0 < α) (hk : 1 < κ) :
      let r := 1 / (κ - 1); let p := α * (κ - 1) / (α * (κ - 1) + 1)
      0 < r ∧ 0 < p ∧ p < 1 ∧ κ = (r + 1) / r ∧ r * p / (1 - p) = α := by
    dsimp only
    have d := sub_pos.mpr hk
    have q := mul_pos hα d
    have v : 0 < α * (κ - 1) + 1 := by linarith
    refine ⟨by positivity, by positivity, (div_lt_one v).mpr (by linarith), ?_, ?_⟩
    · field_simp; ring
    · have e : 1 - α * (κ - 1) / (α * (κ - 1) + 1) = 1 / (α * (κ - 1) + 1) := by field_simp; ring
      rw [e]; field_simp
  refine ⟨fun α κ hα _ => ⟨fun h => ?_, fun h => ?_⟩, ?_, fun h₀ h₁ κ _ => ratio_iff h₀ h₁⟩
  · rcases lt_trichotomy κ 1 with hk | rfl | hk
    · obtain ⟨n, hn, hn', hp⟩ := binomial_parameters hα hk h
      let p : unitInterval := ⟨α * (1 - κ), mul_nonneg hα.le (sub_pos.mpr hk).le, hp⟩
      have hκ : κ = ((n : ℝ) - 1) / n := by
        have E := (eq_div_iff (sub_pos.mpr hk).ne').mp hn'
        apply (eq_div_iff (by exact_mod_cast hn.ne')).mpr; linarith
      exact Or.inl ⟨n, p, hn, hk, hn', rfl, hκ, ode_unique h (ode_binomial hn p hκ rfl)⟩
    · let r : NNReal := ⟨α, hα.le⟩
      let : IsProbabilityMeasure (poissonMeasure r) := inferInstance
      exact Or.inr (Or.inl ⟨rfl, ode_unique (μ := poissonMeasure r) h (ode_poisson hα)⟩)
    · obtain ⟨hr, hp, hp1, hκ, mean⟩ := nbpar hα hk
      refine Or.inr (Or.inr ⟨_, _, hk, hr, hp, hp1, rfl, rfl, hκ,?_⟩)
      rw [mean]; let := isProbabilityMeasure_negBinomialMeasure hr hα.le
      exact ode_unique h (ode_nb hα hr hκ)
  · rcases h with ⟨n, p, hn, _, _, hp, hκ, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨r, p, hk, hr, _, _, hr', hp', hκ, rfl⟩
    · exact ode_binomial hn p hκ hp
    · exact ode_poisson hα
    · rw [hr', hp',(nbpar hα hk).2.2.2.2]; exact ode_nb hα (hr' ▸ hr) (hr' ▸ hκ)
  · intro α hα h
    have H := binomial_parameters hα (by norm_num : (0 : ℝ) < 1) h
    obtain ⟨n, hn, hn', hp⟩ := H
    simp only [sub_zero, div_one, mul_one] at hn' hp
    let p : unitInterval := ⟨α, hα.le, hp⟩
    have eq : ν = binomial 1 p := ode_unique h
      (ode_binomial (n := 1) (by decide) p (by norm_num) (by simp [p]))
    refine ⟨p, rfl, eq, fun x hx => ?_⟩
    rw [eq, pgf_binomial_eq_treeGF]; simp [treeGF, p]

end WantedExt.Biology.PoissonTypeDegreeDistributionsWanted
