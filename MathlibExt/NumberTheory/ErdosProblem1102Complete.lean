/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1102.lean` (google-deepmind/formal-conjectures, commit
377a340f681ca2d40c040537af58e5e8200741b1):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1102
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic
public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.ErdosProblem1102PropertyQDensity
public import MathlibExt.NumberTheory.ErdosProblem1102SlowSquarefreeTranslates
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Order.LiminfLimsup

open Filter
open scoped Topology

namespace MathlibExt.NumberTheory.ErdosProblem1102Wanted

@[expose] public section

/-! Source record `FC-ErdosProblem1102`, ported from FormalConjectures
`ErdosProblems/1102.lean` (`def HasPropertyP`, `HasPropertyQ`, `theorem
erdos_1102.density_zero_of_P`, `exists_sequence_with_P`, `upper_density_Q`,
`lower_density_Q_exists`) and checked against erdosproblems.com/1102. The
four growth-rate claims are separate targets (all proved by van
Doorn and Tao [vDTa25]). Status: resolved true as formalized (whether
`2^n ± 1` or `n! ± 1` have property `P` remains open and is not
formalized). -/

/-- Property-Q sequences of squarefree numbers exist with density
exactly `6 / π ^ 2`. -/
def sharpDensityQ : Prop :=
  ∃ A : ℕ → ℕ, StrictMono A ∧
    (∀ j, Squarefree (A j)) ∧
    HasPropertyQ (Set.range A) ∧
    Tendsto (fun j : ℕ ↦ (j / A j : ℝ)) atTop (𝓝 (6 / Real.pi ^ 2))

end

attribute [local instance] Classical.propDecidable

/-! ### Elementary counting and sieve lemmas -/

private theorem tendsto_prime_square_product :
    Tendsto (fun s : Finset Nat.Primes ↦ ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2)) atTop
      (𝓝 (6 / Real.pi ^ 2)) := by
  have hz := riemannZeta_eulerProduct_hasProd (s := (2 : ℂ)) (by norm_num)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [riemannZeta_two] at hz
  have hinv := hz.inv₀ (div_ne_zero (pow_ne_zero _ hpi) (by norm_num))
  have hcomplex : Tendsto (fun s : Finset Nat.Primes ↦ ∏ p ∈ s, (1 - 1 / (p : ℂ) ^ 2)) atTop
      (𝓝 (6 / (Real.pi : ℂ) ^ 2)) := by
    simpa only [HasProd, SummationFilter.unconditional_filter, Complex.cpow_neg,
      Complex.cpow_two, one_div, inv_inv, inv_div] using hinv
  have hcast : Tendsto (fun s : Finset Nat.Primes ↦
      (algebraMap ℝ ℂ) (∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2))) atTop
      (𝓝 ((algebraMap ℝ ℂ) (6 / Real.pi ^ 2))) := by
    simp only [map_prod, map_sub, map_div₀, map_one, map_pow, map_natCast, map_ofNat]
    simpa only [Complex.coe_algebraMap] using hcomplex
  simpa only [Function.comp_def, Complex.coe_algebraMap, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp hcast

private theorem sum_inv_sq_Ioc_le_sub {B U : ℕ} (hB : 1 ≤ B) (hBU : B ≤ U) :
    ∑ d ∈ Finset.Ioc B U, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (B : ℝ) - 1 / (U : ℝ) := by
  induction U, hBU using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hm1 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm2 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hm1.ne' hm2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private theorem sum_inv_sq_Ioc_le (B U : ℕ) (hB : 1 ≤ B) :
    ∑ d ∈ Finset.Ioc B U, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (B : ℝ) := by
  by_cases hBU : B ≤ U
  · have h := sum_inv_sq_Ioc_le_sub hB hBU
    have hnonneg : (0 : ℝ) ≤ 1 / (U : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

private theorem sum_inv_two_pow_Icc_le_sub {j₀ m : ℕ} (hjm : j₀ ≤ m) :
    ∑ j ∈ Finset.Icc j₀ m, (1 : ℝ) / (2 : ℝ) ^ j ≤
      2 / (2 : ℝ) ^ j₀ - 1 / (2 : ℝ) ^ m := by
  induction m, hjm using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    ring_nf
    exact le_rfl
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hstep : (1 : ℝ) / (2 : ℝ) ^ (m + 1) = 1 / (2 : ℝ) ^ m - 1 / (2 : ℝ) ^ (m + 1) := by
      rw [hpow]; field_simp; ring
    linarith

private theorem sum_inv_two_pow_half_le (r₀ R : ℕ) :
    ∑ r ∈ Finset.Icc r₀ R, (1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) ≤
      4 / ((2 ^ (r₀ / 2) : ℕ) : ℝ) := by
  by_cases hR : r₀ ≤ R
  · have hmaps : ∀ r ∈ Finset.Icc r₀ R, r / 2 ∈ Finset.Icc (r₀ / 2) (R / 2) := by
      intro r hr
      simp only [Finset.mem_Icc] at hr ⊢
      exact ⟨Nat.div_le_div_right hr.1, Nat.div_le_div_right hr.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc
      ∑ j ∈ Finset.Icc (r₀ / 2) (R / 2),
          ∑ r ∈ (Finset.Icc r₀ R).filter (fun r ↦ r / 2 = j),
            (1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.Icc (r₀ / 2) (R / 2), 2 * ((1 : ℝ) / (2 : ℝ) ^ j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hfiber_sub :
              (Finset.Icc r₀ R).filter (fun r ↦ r / 2 = j) ⊆ {2 * j, 2 * j + 1} := by
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_Icc] at hr
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          have hcard : ((Finset.Icc r₀ R).filter (fun r ↦ r / 2 = j)).card ≤ 2 :=
            (Finset.card_le_card hfiber_sub).trans (by
              rw [Finset.card_pair (by omega)])
          have heq : ∑ r ∈ (Finset.Icc r₀ R).filter (fun r ↦ r / 2 = j),
                (1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) =
              (((Finset.Icc r₀ R).filter (fun r ↦ r / 2 = j)).card : ℝ) *
                ((1 : ℝ) / (2 : ℝ) ^ j) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [(Finset.mem_filter.mp hr).2]
            push_cast
            rfl
          rw [heq]
          gcongr
          exact_mod_cast hcard
      _ = 2 * ∑ j ∈ Finset.Icc (r₀ / 2) (R / 2), (1 : ℝ) / (2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (2 / (2 : ℝ) ^ (r₀ / 2) - 1 / (2 : ℝ) ^ (R / 2)) := by
          gcongr
          exact sum_inv_two_pow_Icc_le_sub (Nat.div_le_div_right hR)
      _ ≤ 4 / ((2 ^ (r₀ / 2) : ℕ) : ℝ) := by
          push_cast
          have hnn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (R / 2) := by positivity
          have heq4 : 2 * (2 / (2 : ℝ) ^ (r₀ / 2)) = 4 / (2 : ℝ) ^ (r₀ / 2) := by ring
          linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

private theorem card_range_dvd_add (n x d : ℕ) :
    ((Finset.range x).filter (fun a ↦ d ∣ n + a)).card ≤ x / d + 1 := by
  let f : ℕ → ℕ := fun a ↦ a / d
  have hmaps : Set.MapsTo f ((Finset.range x).filter (fun a ↦ d ∣ n + a))
      (Finset.range (x / d + 1)) := by
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right ha.1.le)
  have hinj : Set.InjOn f ((Finset.range x).filter (fun a ↦ d ∣ n + a)) := by
    intro a₁ ha₁ a₂ ha₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have hdiv : a₁ % d = a₂ % d := by
      have h1 : n + a₁ ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr ha₁.2
      have h2 : n + a₂ ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr ha₂.2
      exact Nat.ModEq.add_left_cancel' n (h1.trans h2.symm)
    have hq : a₁ / d = a₂ / d := hEq
    calc
      a₁ = d * (a₁ / d) + a₁ % d := (Nat.div_add_mod a₁ d).symm
      _ = d * (a₂ / d) + a₂ % d := by rw [hq, hdiv]
      _ = a₂ := Nat.div_add_mod a₂ d
  simpa using Finset.card_le_card_of_injOn f hmaps hinj

private theorem card_Ico_dvd_mul_add (a M T d : ℕ) (hcop : d.Coprime M) :
    ((Finset.Ico T (2 * T)).filter (fun t ↦ d ∣ t * M + a)).card ≤ T / d + 1 := by
  let f : ℕ → ℕ := fun t ↦ (t - T) / d
  have hmaps : Set.MapsTo f ((Finset.Ico T (2 * T)).filter (fun t ↦ d ∣ t * M + a))
      (Finset.range (T / d + 1)) := by
    intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ht ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have hinj : Set.InjOn f ((Finset.Ico T (2 * T)).filter (fun t ↦ d ∣ t * M + a)) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
    have hmod : (t₁ - T) % d = (t₂ - T) % d := by
      have hdvd_diff :
          ∀ u v, v ≤ u → d ∣ u * M + a → d ∣ v * M + a → d ∣ u - v := by
        intro u v huv hu hv
        have h1 : d ∣ (u * M + a) - (v * M + a) := Nat.dvd_sub hu hv
        have h2 : (u * M + a) - (v * M + a) = (u - v) * M := by
          rw [Nat.add_sub_add_right, ← Nat.sub_mul]
        rw [h2] at h1
        exact hcop.dvd_of_dvd_mul_right h1
      rcases le_total t₁ t₂ with hle | hle
      · obtain ⟨k, hk⟩ := hdvd_diff t₂ t₁ hle ht₂.2 ht₁.2
        have hsub : t₂ - T = (t₁ - T) + d * k := by omega
        rw [hsub, Nat.add_mul_mod_self_left]
      · obtain ⟨k, hk⟩ := hdvd_diff t₁ t₂ hle ht₁.2 ht₂.2
        have hsub : t₁ - T = (t₂ - T) + d * k := by omega
        rw [hsub, Nat.add_mul_mod_self_left]
    have hq : (t₁ - T) / d = (t₂ - T) / d := hEq
    have hsubEq : t₁ - T = t₂ - T := by
      calc
        t₁ - T = d * ((t₁ - T) / d) + (t₁ - T) % d := (Nat.div_add_mod _ _).symm
        _ = d * ((t₂ - T) / d) + (t₂ - T) % d := by rw [hq, hmod]
        _ = t₂ - T := Nat.div_add_mod _ _
    omega
  simpa using Finset.card_le_card_of_injOn f hmaps hinj

private theorem card_range_large_sq_le (n x B U : ℕ) (hB : 1 ≤ B) :
    (((Finset.range x).filter
        (fun a ↦ ∃ d, B < d ∧ d ≤ U ∧ d ^ 2 ∣ n + a)).card : ℝ) ≤
      (x : ℝ) / (B : ℝ) + (U : ℝ) := by
  have hsub : (Finset.range x).filter (fun a ↦ ∃ d, B < d ∧ d ≤ U ∧ d ^ 2 ∣ n + a) ⊆
      (Finset.Ioc B U).biUnion (fun d ↦ (Finset.range x).filter (fun a ↦ d ^ 2 ∣ n + a)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    rcases ha.2 with ⟨d, hBd, hdU, hdvd⟩
    simp only [Finset.mem_biUnion, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range]
    exact ⟨d, ⟨hBd, hdU⟩, ha.1, hdvd⟩
  have hcard :
      ((Finset.range x).filter (fun a ↦ ∃ d, B < d ∧ d ≤ U ∧ d ^ 2 ∣ n + a)).card ≤
      ∑ d ∈ Finset.Ioc B U, (x / d ^ 2 + 1) := by
    calc
      _ ≤ ((Finset.Ioc B U).biUnion
            (fun d ↦ (Finset.range x).filter (fun a ↦ d ^ 2 ∣ n + a))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ d ∈ Finset.Ioc B U, ((Finset.range x).filter (fun a ↦ d ^ 2 ∣ n + a)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.Ioc B U, (x / d ^ 2 + 1) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        exact card_range_dvd_add n x (d ^ 2)
  calc
    (((Finset.range x).filter (fun a ↦ ∃ d, B < d ∧ d ≤ U ∧ d ^ 2 ∣ n + a)).card : ℝ)
      ≤ ∑ d ∈ Finset.Ioc B U, ((x / d ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ d ∈ Finset.Ioc B U, ((x : ℝ) / (d : ℝ) ^ 2 + 1) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        simp only [Finset.mem_Ioc] at hd
        have hd0 : 0 < d := by omega
        push_cast
        gcongr
        exact (le_div_iff₀ (by positivity)).2 (by exact_mod_cast Nat.div_mul_le_self x (d ^ 2))
    _ = (x : ℝ) * (∑ d ∈ Finset.Ioc B U, (1 : ℝ) / (d : ℝ) ^ 2) +
          ((Finset.Ioc B U).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun d _ ↦ by ring
    _ ≤ (x : ℝ) * (1 / (B : ℝ)) + (U : ℝ) := by
        gcongr
        · exact sum_inv_sq_Ioc_le B U hB
        · exact_mod_cast (show (Finset.Ioc B U).card ≤ U by
            rw [Nat.card_Ioc]; omega)
    _ = (x : ℝ) / (B : ℝ) + (U : ℝ) := by ring

private theorem card_range_prime_sq_tail_le (n x B : ℕ) (hB : 1 ≤ B) :
    (((Finset.range x).filter
        (fun a ↦ 0 < n + a ∧ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ n + a)).card : ℝ) ≤
      (x : ℝ) / (B : ℝ) + (Nat.sqrt (n + x) : ℝ) := by
  have hsub : (Finset.range x).filter
        (fun a ↦ 0 < n + a ∧ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ n + a) ⊆
      (Finset.range x).filter
        (fun a ↦ ∃ d, B < d ∧ d ≤ Nat.sqrt (n + x) ∧ d ^ 2 ∣ n + a) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    rcases ha.2.2 with ⟨p, hBp, _, hdvd⟩
    refine ⟨ha.1, p, hBp, ?_, hdvd⟩
    rw [Nat.le_sqrt]
    have hle : p ^ 2 ≤ n + a := Nat.le_of_dvd ha.2.1 hdvd
    nlinarith
  calc
    _ ≤ (((Finset.range x).filter
          (fun a ↦ ∃ d, B < d ∧ d ≤ Nat.sqrt (n + x) ∧ d ^ 2 ∣ n + a)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (x : ℝ) / (B : ℝ) + (Nat.sqrt (n + x) : ℝ) :=
        card_range_large_sq_le n x B (Nat.sqrt (n + x)) hB

private theorem card_Ico_prime_sq_tail_le (a P M T B U : ℕ)
    (hB : 1 ≤ B) (hPB : P ≤ B) (hTM : 0 < T * M)
    (hU : 2 * T * M + a ≤ U ^ 2)
    (hM_cop : ∀ p, P < p → p.Prime → (p ^ 2).Coprime M) :
    (((Finset.Ico T (2 * T)).filter
        (fun t ↦ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ t * M + a)).card : ℝ) ≤
      (T : ℝ) / (B : ℝ) + (U : ℝ) := by
  have hsub : (Finset.Ico T (2 * T)).filter
        (fun t ↦ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ t * M + a) ⊆
      ((Finset.Ioc B U).filter Nat.Prime).biUnion
        (fun p ↦ (Finset.Ico T (2 * T)).filter (fun t ↦ p ^ 2 ∣ t * M + a)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht
    rcases ht.2 with ⟨p, hBp, hp, hdvd⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
    have hpos : 0 < t * M + a := by
      have : T * M ≤ t * M := Nat.mul_le_mul_right M ht.1.1
      omega
    have hp2 : p ^ 2 ≤ U ^ 2 := by
      have h1 : p ^ 2 ≤ t * M + a := Nat.le_of_dvd hpos hdvd
      have h2 : t * M ≤ 2 * T * M := Nat.mul_le_mul_right M ht.1.2.le
      omega
    have hpU : p ≤ U := by nlinarith
    exact ⟨p, ⟨⟨hBp, hpU⟩, hp⟩, ht.1, hdvd⟩
  have hcard : ((Finset.Ico T (2 * T)).filter
        (fun t ↦ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ t * M + a)).card ≤
      ∑ p ∈ (Finset.Ioc B U).filter Nat.Prime, (T / p ^ 2 + 1) := by
    calc
      _ ≤ (((Finset.Ioc B U).filter Nat.Prime).biUnion
            (fun p ↦ (Finset.Ico T (2 * T)).filter (fun t ↦ p ^ 2 ∣ t * M + a))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ p ∈ (Finset.Ioc B U).filter Nat.Prime,
            ((Finset.Ico T (2 * T)).filter (fun t ↦ p ^ 2 ∣ t * M + a)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ p ∈ (Finset.Ioc B U).filter Nat.Prime, (T / p ^ 2 + 1) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
        exact card_Ico_dvd_mul_add a M T (p ^ 2)
          (hM_cop p (lt_of_le_of_lt hPB hp.1.1) hp.2)
  calc
    (((Finset.Ico T (2 * T)).filter
        (fun t ↦ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ t * M + a)).card : ℝ)
      ≤ ∑ p ∈ (Finset.Ioc B U).filter Nat.Prime, ((T / p ^ 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ ≤ ∑ d ∈ Finset.Ioc B U, ((T : ℝ) / (d : ℝ) ^ 2 + 1) := by
        calc
          _ ≤ ∑ p ∈ (Finset.Ioc B U).filter Nat.Prime, ((T : ℝ) / (p : ℝ) ^ 2 + 1) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
              have hp0 : 0 < p := hp.2.pos
              push_cast
              gcongr
              exact (le_div_iff₀ (by positivity)).2
                (by exact_mod_cast Nat.div_mul_le_self T (p ^ 2))
          _ ≤ ∑ d ∈ Finset.Ioc B U, ((T : ℝ) / (d : ℝ) ^ 2 + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ ↦ by positivity)
    _ = (T : ℝ) * (∑ d ∈ Finset.Ioc B U, (1 : ℝ) / (d : ℝ) ^ 2) +
          ((Finset.Ioc B U).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun d _ ↦ by ring
    _ ≤ (T : ℝ) * (1 / (B : ℝ)) + (U : ℝ) := by
        gcongr
        · exact sum_inv_sq_Ioc_le B U hB
        · exact_mod_cast (show (Finset.Ioc B U).card ≤ U by
            rw [Nat.card_Ioc]; omega)
    _ = (T : ℝ) / (B : ℝ) + (U : ℝ) := by ring

/-! ### Lower bound on the count of squarefree integers -/

private theorem card_coprime_prime_sq_ge (s : Finset Nat.Primes) (x : ℕ) :
    (x / (∏ p ∈ s, (p : ℕ) ^ 2)) * (∏ p ∈ s, ((p : ℕ) ^ 2 - 1)) ≤
      ((Finset.range x).filter (fun a ↦ ∀ p ∈ s, ¬ (p : ℕ) ^ 2 ∣ a)).card := by
  classical
  let q (p : Nat.Primes) : ℕ := (p : ℕ) ^ 2
  let M : ℕ := ∏ p ∈ s, q p
  have hM : 0 < M := Finset.prod_pos fun p _ ↦ pow_pos p.prop.pos _
  let (p : Nat.Primes) : NeZero (q p) := ⟨pow_ne_zero _ p.prop.ne_zero⟩
  let φ : Fin M → (∀ p : s, ZMod (q p.1)) := fun r p ↦ (r.1 : ZMod (q p.1))
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ hEq
    have hcop : s.toList.Pairwise (fun p t ↦ (q p).Coprime (q t)) :=
      s.nodup_toList.imp (fun {p t} hpt ↦ Nat.coprime_pow_primes _ _ p.prop t.prop
        (Nat.Primes.coe_nat_injective.ne hpt))
    have hmod : r₁.1 ≡ r₂.1 [MOD M] := by
      have hmod' : r₁.1 ≡ r₂.1 [MOD (s.toList.map q).prod] := by
        apply (Nat.modEq_list_map_prod_iff hcop).2
        intro p hp
        have heq : (r₁.1 : ZMod (q p)) = (r₂.1 : ZMod (q p)) :=
          congrFun hEq ⟨p, Finset.mem_toList.mp hp⟩
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
      rwa [s.prod_map_toList q] at hmod'
    apply Fin.ext
    have h1 : r₁.1 % M = r₁.1 := Nat.mod_eq_of_lt r₁.2
    have h2 : r₂.1 % M = r₂.1 := Nat.mod_eq_of_lt r₂.2
    rw [← h1, ← h2]
    exact hmod
  have hcard_eq : Fintype.card (Fin M) = Fintype.card (∀ p : s, ZMod (q p.1)) := by
    simp only [Fintype.card_fin, Fintype.card_pi, ZMod.card]
    exact (Finset.prod_coe_sort s q).symm
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, hcard_eq⟩
  let e := Equiv.ofBijective φ hφ_bij
  let R (p : s) := {z : ZMod (q p.1) // z ≠ 0}
  let ψ : Fin (x / M) × (∀ p : s, R p) →
      {a // a ∈ (Finset.range x).filter (fun a ↦ ∀ p ∈ s, ¬ q p ∣ a)} :=
    fun ⟨b, u⟩ ↦
      let r : Fin M := e.symm (fun p ↦ (u p).1)
      ⟨b.1 * M + r.1, by
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · have h1 : (b.1 + 1) * M ≤ (x / M) * M := Nat.mul_le_mul_right M b.2
          have h2 : (x / M) * M ≤ x := Nat.div_mul_le_self x M
          have h3 : b.1 * M + r.1 < (b.1 + 1) * M := by nlinarith [r.2]
          omega
        · intro p hp hdvd
          have hdivM : q p ∣ M := Finset.dvd_prod_of_mem q hp
          have hdivr : q p ∣ r.1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hdivM b.1)).mp hdvd
          have hz : (r.1 : ZMod (q p)) = 0 := (ZMod.natCast_eq_zero_iff r.1 (q p)).mpr hdivr
          have happly : φ r ⟨p, hp⟩ = (u ⟨p, hp⟩).1 :=
            congrFun (e.apply_symm_apply (fun p' ↦ (u p').1)) ⟨p, hp⟩
          exact (u ⟨p, hp⟩).2 (happly.symm.trans hz)⟩
  have hψ_inj : Function.Injective ψ := by
    intro ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ hEq
    have hval : b₁.1 * M + (e.symm (fun p ↦ (u₁ p).1)).1 =
        b₂.1 * M + (e.symm (fun p ↦ (u₂ p).1)).1 := congrArg Subtype.val hEq
    have hr₁ : (e.symm (fun p ↦ (u₁ p).1)).1 < M := (e.symm _).2
    have hr₂ : (e.symm (fun p ↦ (u₂ p).1)).1 < M := (e.symm _).2
    have hb : b₁.1 = b₂.1 := by
      have h1 : (b₁.1 * M + (e.symm (fun p ↦ (u₁ p).1)).1) / M = b₁.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hr₁, zero_add]
      have h2 : (b₂.1 * M + (e.symm (fun p ↦ (u₂ p).1)).1) / M = b₂.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hr₂, zero_add]
      rw [← h1, hval, h2]
    have hr : e.symm (fun p ↦ (u₁ p).1) = e.symm (fun p ↦ (u₂ p).1) :=
      Fin.ext (by nlinarith)
    have hu : (fun p ↦ (u₁ p).1) = (fun p ↦ (u₂ p).1) := e.symm.injective hr
    exact Prod.ext (Fin.ext hb) (funext fun p ↦ Subtype.ext (congrFun hu p))
  have hle := Fintype.card_le_of_injective ψ hψ_inj
  have hcardR (p : s) : Fintype.card (R p) = q p.1 - 1 := by
    change Fintype.card {z : ZMod (q p.1) // ¬ z = 0} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, hcardR,
    Fintype.card_coe] at hle
  rw [Finset.prod_coe_sort s (fun p ↦ q p - 1)] at hle
  exact hle

private def primesUpTo (B : ℕ) : Finset Nat.Primes :=
  (Finset.range (B + 1)).subtype Nat.Prime

private theorem mem_primesUpTo {B : ℕ} {p : Nat.Primes} :
    p ∈ primesUpTo B ↔ (p : ℕ) ≤ B := by
  have h : (p : ℕ) ∈ Finset.range (B + 1) ↔ (p : ℕ) ≤ B := by
    rw [Finset.mem_range]
    omega
  exact (Finset.mem_subtype (s := Finset.range (B + 1)) (p := Nat.Prime) (a := p)).trans h

private theorem card_squarefree_ge (B x : ℕ) (hB : 1 ≤ B) :
    (((x / (∏ p ∈ primesUpTo B, (p : ℕ) ^ 2)) *
        (∏ p ∈ primesUpTo B, ((p : ℕ) ^ 2 - 1)) : ℕ) : ℝ) -
      (x : ℝ) / (B : ℝ) - (Nat.sqrt x : ℝ) - 1 ≤
      (((Finset.range x).filter Squarefree).card : ℝ) := by
  let s := primesUpTo B
  have hsub : (Finset.range x).filter (fun a ↦ ∀ p ∈ s, ¬ (p : ℕ) ^ 2 ∣ a) ⊆
      ((Finset.range x).filter Squarefree) ∪
      ((Finset.range x).filter
        (fun a ↦ 0 < 0 + a ∧ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ 0 + a)) ∪
      {0} := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    by_cases ha0 : a = 0
    · exact Or.inr ha0
    · by_cases hsq : Squarefree a
      · exact Or.inl (Or.inl ⟨ha.1, hsq⟩)
      · refine Or.inl (Or.inr ⟨ha.1, by omega, ?_⟩)
        rw [Nat.squarefree_iff_prime_squarefree] at hsq
        push Not at hsq
        rcases hsq with ⟨p, hp, hdvd⟩
        have hp2 : p ^ 2 ∣ a := by simpa [pow_two] using hdvd
        have hBp : B < p := by
          by_contra hle
          push Not at hle
          exact ha.2 ⟨p, hp⟩ (mem_primesUpTo.mpr hle) hp2
        exact ⟨p, hBp, hp, by simpa using hp2⟩
  have hcard1 : ((Finset.range x).filter (fun a ↦ ∀ p ∈ s, ¬ (p : ℕ) ^ 2 ∣ a)).card ≤
      ((Finset.range x).filter Squarefree).card +
      ((Finset.range x).filter
        (fun a ↦ 0 < 0 + a ∧ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ 0 + a)).card + 1 := by
    calc
      _ ≤ (((Finset.range x).filter Squarefree) ∪
            ((Finset.range x).filter
              (fun a ↦ 0 < 0 + a ∧
                ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ 0 + a)) ∪ {0}).card :=
        Finset.card_le_card hsub
      _ ≤ (((Finset.range x).filter Squarefree) ∪
            ((Finset.range x).filter
              (fun a ↦ 0 < 0 + a ∧ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ 0 + a))).card + 1 :=
        (Finset.card_union_le _ _).trans (by simp)
      _ ≤ _ := by gcongr; exact Finset.card_union_le _ _
  have h1 :
      (((x / (∏ p ∈ s, (p : ℕ) ^ 2)) * (∏ p ∈ s, ((p : ℕ) ^ 2 - 1)) : ℕ) : ℝ) ≤
      (((Finset.range x).filter (fun a ↦ ∀ p ∈ s, ¬ (p : ℕ) ^ 2 ∣ a)).card : ℝ) := by
    exact_mod_cast card_coprime_prime_sq_ge s x
  have h2 :
      (((Finset.range x).filter (fun a ↦ ∀ p ∈ s, ¬ (p : ℕ) ^ 2 ∣ a)).card : ℝ) ≤
      (((Finset.range x).filter Squarefree).card : ℝ) +
      (((Finset.range x).filter
        (fun a ↦ 0 < 0 + a ∧
          ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ 0 + a)).card : ℝ) + 1 := by
    exact_mod_cast hcard1
  have h3 := card_range_prime_sq_tail_le 0 x B hB
  simp only [zero_add] at h2 h3
  linarith

/-! ### Recursive construction of `(n_k, S_k)` -/

private structure Stage (k : ℕ) where
  n : ℕ
  S : Finset ℕ
  P : ℕ
  hn_lower : (64 * (k + 2)) ^ 2 ≤ n
  hS_lt : ∀ a ∈ S, a < n
  hS_sq : ∀ a ∈ S, Squarefree a
  hS_shift : ∀ a ∈ S, Squarefree (n + a)
  hP_ge : 4 * (k + 1) ≤ P
  hP_dvd : ∀ p, p ≤ P → p.Prime → p ^ 2 ∣ n

private theorem sum_dyad_inner_le (P M T U r R : ℕ)
    (hP1 : 1 ≤ P) (hTM_pos : 0 < T * M) (hr : r ≤ R)
    (h2R_lt : 2 ^ R < 4 * T * M) (hU_sq : 6 * T * M ≤ U ^ 2)
    (hM_cop : ∀ p, P < p → p.Prime → (p ^ 2).Coprime M) :
    ∑ t ∈ Finset.Ico T (2 * T),
        (((Finset.range (2 ^ r)).filter
          (fun a ↦ ∃ p, max P (2 ^ (r / 2)) < p ∧ p.Prime ∧
            p ^ 2 ∣ t * M + a)).card : ℝ) /
          ((2 ^ r : ℕ) : ℝ) ≤
      ((1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) + (U : ℝ) / (T : ℝ)) * (T : ℝ) := by
  have hT_pos : 0 < T := Nat.pos_of_mul_pos_right hTM_pos
  rw [← Finset.sum_div]
  have hswap : ∑ t ∈ Finset.Ico T (2 * T),
      (((Finset.range (2 ^ r)).filter
        (fun a ↦ ∃ p, max P (2 ^ (r / 2)) < p ∧ p.Prime ∧
          p ^ 2 ∣ t * M + a)).card : ℝ) =
      ∑ a ∈ Finset.range (2 ^ r), (((Finset.Ico T (2 * T)).filter
        (fun t ↦ ∃ p, max P (2 ^ (r / 2)) < p ∧ p.Prime ∧
          p ^ 2 ∣ t * M + a)).card : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    congr 1
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have hterm : ∀ a ∈ Finset.range (2 ^ r),
      (((Finset.Ico T (2 * T)).filter
        (fun t ↦ ∃ p, max P (2 ^ (r / 2)) < p ∧ p.Prime ∧
          p ^ 2 ∣ t * M + a)).card : ℝ) ≤
        (T : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) + (U : ℝ) := by
    intro a ha
    simp only [Finset.mem_range] at ha
    have h2r_le : 2 ^ r ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hr
    have hUa : 2 * T * M + a ≤ U ^ 2 := by nlinarith
    have h1 := card_Ico_prime_sq_tail_le a P M T (max P (2 ^ (r / 2))) U
      (hP1.trans (le_max_left _ _)) (le_max_left _ _) hTM_pos hUa hM_cop
    have hmax : ((2 ^ (r / 2) : ℕ) : ℝ) ≤ ((max P (2 ^ (r / 2)) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right P (2 ^ (r / 2))
    have hdiv : (T : ℝ) / ((max P (2 ^ (r / 2)) : ℕ) : ℝ) ≤
        (T : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hmax
    linarith
  calc
    (∑ a ∈ Finset.range (2 ^ r), (((Finset.Ico T (2 * T)).filter
        (fun t ↦ ∃ p, max P (2 ^ (r / 2)) < p ∧ p.Prime ∧
          p ^ 2 ∣ t * M + a)).card : ℝ)) /
        ((2 ^ r : ℕ) : ℝ)
      ≤ (∑ _a ∈ Finset.range (2 ^ r), ((T : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) + (U : ℝ))) /
          ((2 ^ r : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
    _ = ((2 ^ r : ℕ) : ℝ) * ((T : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) + (U : ℝ)) /
          ((2 ^ r : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ((1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) + (U : ℝ) / (T : ℝ)) * (T : ℝ) := by
        have hTne : (T : ℝ) ≠ 0 := by positivity
        have h2ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp

private theorem sum_f₁_le (S : Finset ℕ) (P M T U n : ℕ)
    (hP1 : 1 ≤ P) (hP_card : 4 * S.card < P) (hTM_pos : 0 < T * M)
    (hTM_ge : n ≤ T * M) (hU_sq : 6 * T * M ≤ U ^ 2)
    (hS_lt : ∀ a ∈ S, a < n) (hS_sq : ∀ a ∈ S, Squarefree a)
    (hM_dvd : ∀ p, p ≤ P → p.Prime → p ^ 2 ∣ M)
    (hM_cop : ∀ p, P < p → p.Prime → (p ^ 2).Coprime M)
    (hU_bd : (S.card : ℝ) * ((U : ℝ) / (T : ℝ)) ≤ 1 / 8) :
    ∑ t ∈ Finset.Ico T (2 * T),
        ((S.filter (fun a ↦ ¬ Squarefree (t * M + a))).card : ℝ) ≤
      (3 / 8 : ℝ) * (T : ℝ) := by
  have hT_pos : 0 < T := Nat.pos_of_mul_pos_right hTM_pos
  have hswap : ∑ t ∈ Finset.Ico T (2 * T),
      ((S.filter (fun a ↦ ¬ Squarefree (t * M + a))).card : ℝ) =
      ∑ a ∈ S, (((Finset.Ico T (2 * T)).filter
        (fun t ↦ ¬ Squarefree (t * M + a))).card : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    congr 1
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have hterm : ∀ a ∈ S,
      (((Finset.Ico T (2 * T)).filter (fun t ↦ ¬ Squarefree (t * M + a))).card : ℝ) ≤
        (T : ℝ) / (P : ℝ) + (U : ℝ) := by
    intro a ha
    have hsub : (Finset.Ico T (2 * T)).filter (fun t ↦ ¬ Squarefree (t * M + a)) ⊆
        (Finset.Ico T (2 * T)).filter
          (fun t ↦ ∃ p, P < p ∧ p.Prime ∧ p ^ 2 ∣ t * M + a) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
      refine ⟨ht.1, ?_⟩
      have hnsq := ht.2
      rw [Nat.squarefree_iff_prime_squarefree] at hnsq
      push Not at hnsq
      rcases hnsq with ⟨p, hp, hdvd⟩
      have hp2 : p ^ 2 ∣ t * M + a := by simpa [pow_two] using hdvd
      have hPp : P < p := by
        by_contra hle
        push Not at hle
        have hdivM : p ^ 2 ∣ M := hM_dvd p hle hp
        have hdiva : p ^ 2 ∣ a := (Nat.dvd_add_right (dvd_mul_of_dvd_right hdivM t)).mp hp2
        exact Nat.squarefree_iff_prime_squarefree.mp (hS_sq a ha) p hp
          (by simpa [pow_two] using hdiva)
      exact ⟨p, hPp, hp, hp2⟩
    have ha_lt : a < T * M := (hS_lt a ha).trans_le hTM_ge
    have hUa : 2 * T * M + a ≤ U ^ 2 := by nlinarith
    calc
      _ ≤ (((Finset.Ico T (2 * T)).filter
            (fun t ↦ ∃ p, P < p ∧ p.Prime ∧ p ^ 2 ∣ t * M + a)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (T : ℝ) / (P : ℝ) + (U : ℝ) :=
          card_Ico_prime_sq_tail_le a P M T P U hP1 le_rfl hTM_pos hUa hM_cop
  have hP_bd : (S.card : ℝ) / (P : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : (4 * S.card : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_card.le
    linarith
  calc
    ∑ a ∈ S, (((Finset.Ico T (2 * T)).filter
        (fun t ↦ ¬ Squarefree (t * M + a))).card : ℝ)
      ≤ ∑ _a ∈ S, ((T : ℝ) / (P : ℝ) + (U : ℝ)) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * ((T : ℝ) / (P : ℝ) + (U : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((S.card : ℝ) / (P : ℝ) + (S.card : ℝ) * ((U : ℝ) / (T : ℝ))) * (T : ℝ) := by
        have hTne : (T : ℝ) ≠ 0 := by positivity
        field_simp
    _ ≤ (1 / 4 + 1 / 8 : ℝ) * (T : ℝ) := by gcongr
    _ = (3 / 8 : ℝ) * (T : ℝ) := by ring

private theorem exists_next_stage {k : ℕ} (st : Stage k) :
    ∃ st' : Stage (k + 1),
      (k + 2) * st.n ≤ st'.n ∧
      st'.S = st.S ∪ ((Finset.Ico st.n st'.n).filter
        (fun a ↦ Squarefree a ∧ Squarefree (st'.n + a))) ∧
      ∀ r ∈ Finset.Icc (Nat.clog 2 st.n) (Nat.clog 2 st'.n),
        (((Finset.range (2 ^ r)).filter
          (fun a ↦ ∃ p, max st'.P (2 ^ (r / 2)) < p ∧ p.Prime ∧
            p ^ 2 ∣ st'.n + a)).card : ℝ) ≤
          (2 ^ r : ℝ) / (2 * (k + 2 : ℝ)) := by
  let P : ℕ := max (4 * st.S.card + 1) (4 * (k + 2))
  have hP1 : 1 ≤ P := by omega
  have hP_card : 4 * st.S.card < P := by omega
  have hP_k : 4 * (k + 2) ≤ P := le_max_right _ _
  let M : ℕ := ∏ p ∈ (Finset.range (P + 1)).filter Nat.Prime, p ^ 2
  have hM_pos : 0 < M := Finset.prod_pos fun p hp ↦ pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hM_dvd : ∀ p, p ≤ P → p.Prime → p ^ 2 ∣ M := by
    intro p hp hpr
    exact Finset.dvd_prod_of_mem (fun q ↦ q ^ 2)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩)
  have hM_cop : ∀ p, P < p → p.Prime → (p ^ 2).Coprime M := by
    intro p hPp hpr
    refine Nat.Coprime.prod_right fun q hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    exact Nat.coprime_pow_primes 2 2 hpr hq.2 (by omega)
  let m₀ : ℕ := Nat.clog 2 (2 * M) + 1
  have hm₀ : 2 * M ≤ 2 ^ m₀ := Nat.le_pow_clog (by norm_num) (2 * M) |>.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  let C : ℕ := Nat.sqrt (6 * M) + 1
  have hC_sq : 6 * M ≤ C ^ 2 := by
    have hlt := Nat.lt_succ_sqrt (6 * M)
    dsimp [C]
    nlinarith
  have hv_ex : ∃ v : ℕ, (k + 2) * st.n ≤ v ∧ (64 * (k + 3)) ^ 2 ≤ v ∧
      8 * st.S.card * C ≤ v ∧ 8 * (k + 2) * (m₀ + 5) * C ≤ v :=
    ⟨(k + 2) * st.n + (64 * (k + 3)) ^ 2 + 8 * st.S.card * C +
      8 * (k + 2) * (m₀ + 5) * C + 1, by omega, by omega, by omega, by omega⟩
  obtain ⟨v, hv_n, hv_lb, hv_card, hv_err⟩ := hv_ex
  let T : ℕ := 16 ^ v
  have hT_eq : T = (4 ^ v) ^ 2 := by
    dsimp [T]
    rw [← pow_mul, show 16 = 4 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have hT_pow2 : T = 2 ^ (4 * v) := by
    dsimp [T]
    rw [show 16 = 2 ^ 4 by norm_num, ← pow_mul]
  have hT_pos : 0 < T := by positivity
  have hTM_pos : 0 < T * M := Nat.mul_pos hT_pos hM_pos
  have hv_le_pow2 : v < 2 ^ v := Nat.lt_two_pow_self
  have h4v_ge : 2 ^ v ≤ 4 ^ v := Nat.pow_le_pow_left (by norm_num) v
  have hT_ge_n : (k + 2) * st.n ≤ T * M := by
    have h2 : v ≤ T := by
      calc v ≤ 2 ^ v := hv_le_pow2.le
      _ ≤ 4 ^ v := h4v_ge
      _ ≤ (4 ^ v) ^ 2 := Nat.le_self_pow (by norm_num) _
      _ = T := hT_eq.symm
    exact hv_n.trans (h2.trans (Nat.le_mul_of_pos_right T hM_pos))
  have hT_ge_lb : (64 * (k + 3)) ^ 2 ≤ T * M := by
    have h2 : v ≤ T := by
      calc v ≤ 2 ^ v := hv_le_pow2.le
      _ ≤ 4 ^ v := h4v_ge
      _ ≤ (4 ^ v) ^ 2 := Nat.le_self_pow (by norm_num) _
      _ = T := hT_eq.symm
    exact hv_lb.trans (h2.trans (Nat.le_mul_of_pos_right T hM_pos))
  let r₀ : ℕ := Nat.clog 2 st.n
  let R : ℕ := Nat.clog 2 (2 * T * M)
  have hR_le : R ≤ 4 * v + m₀ := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    calc
      2 * T * M = T * (2 * M) := by ring
      _ ≤ 2 ^ (4 * v) * 2 ^ m₀ := by rw [← hT_pow2]; exact Nat.mul_le_mul_left T hm₀
      _ = 2 ^ (4 * v + m₀) := (pow_add 2 (4 * v) m₀).symm
  have h2R_lt : 2 ^ R < 4 * T * M := by
    by_cases hR0 : R = 0
    · rw [hR0]; nlinarith
    · have h2TM : 1 < 2 * T * M := by nlinarith
      have hlt : 2 ^ (R - 1) < 2 * T * M := Nat.pow_pred_clog_lt_self (b := 2) h2TM
      have hpow : 2 ^ R = 2 * 2 ^ (R - 1) := by
        conv_lhs => rw [show R = (R - 1) + 1 by omega, pow_succ, mul_comm]
      nlinarith
  let U : ℕ := C * 4 ^ v
  have hU_sq : 6 * T * M ≤ U ^ 2 := by
    dsimp [U]
    rw [mul_pow, ← hT_eq]
    calc 6 * T * M = (6 * M) * T := by ring
    _ ≤ C ^ 2 * T := Nat.mul_le_mul_right T hC_sq
  have hU_div : (U : ℝ) / (T : ℝ) = (C : ℝ) / (4 ^ v : ℝ) := by
    dsimp [U]
    rw [hT_eq]
    push_cast
    have h4ne : ((4 : ℝ) ^ v) ≠ 0 := by positivity
    field_simp
  -- Objective function g(t) on t ∈ [T, 2T)
  let f₁ (t : ℕ) : ℕ := (st.S.filter (fun a ↦ ¬ Squarefree (t * M + a))).card
  let bad (t r : ℕ) : ℕ := ((Finset.range (2 ^ r)).filter
    (fun a ↦ ∃ p, max P (2 ^ (r / 2)) < p ∧ p.Prime ∧ p ^ 2 ∣ t * M + a)).card
  let g (t : ℕ) : ℝ := (f₁ t : ℝ) +
    2 * (k + 2 : ℝ) * ∑ r ∈ Finset.Icc r₀ R, (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ)
  -- Bound the sum of f₁(t) over t ∈ [T, 2T)
  have hsum_f₁ :
      ∑ t ∈ Finset.Ico T (2 * T), (f₁ t : ℝ) ≤ (3 / 8 : ℝ) * (T : ℝ) := by
    have hU_bd : (st.S.card : ℝ) * ((U : ℝ) / (T : ℝ)) ≤ 1 / 8 := by
      rw [hU_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h1 : (8 * st.S.card * C : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_card
      have h2 : (v : ℝ) ≤ (4 ^ v : ℝ) := by exact_mod_cast hv_le_pow2.le.trans h4v_ge
      linarith
    exact sum_f₁_le st.S P M T U st.n hP1 hP_card hTM_pos
      ((Nat.le_mul_of_pos_left st.n (by omega : 0 < k + 2)).trans hT_ge_n)
      hU_sq st.hS_lt st.hS_sq hM_dvd hM_cop hU_bd
  -- Bound the sum of the dyadic term over t ∈ [T, 2T)
  have hsum_dyad : 2 * (k + 2 : ℝ) *
      ∑ t ∈ Finset.Ico T (2 * T),
        ∑ r ∈ Finset.Icc r₀ R, (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (T : ℝ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.Icc r₀ R,
        ∑ t ∈ Finset.Ico T (2 * T), (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤
          ((1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) + (U : ℝ) / (T : ℝ)) * (T : ℝ) :=
      fun r hr ↦
      sum_dyad_inner_le P M T U r R hP1 hTM_pos (Finset.mem_Icc.mp hr).2 h2R_lt hU_sq hM_cop
    have hj₀ : 32 * (k + 2) ≤ 2 ^ (r₀ / 2) := by
      have h1 : st.n ≤ 2 ^ r₀ := Nat.le_pow_clog (by norm_num) st.n
      have h2 : 2 ^ r₀ ≤ 2 * (2 ^ (r₀ / 2)) ^ 2 := by
        have hr : r₀ ≤ 2 * (r₀ / 2) + 1 := by omega
        calc 2 ^ r₀ ≤ 2 ^ (2 * (r₀ / 2) + 1) := Nat.pow_le_pow_right (by norm_num) hr
        _ = 2 * (2 ^ (r₀ / 2)) ^ 2 := by
            rw [pow_succ, mul_comm _ 2, mul_comm 2 (r₀ / 2), pow_mul]
      have h3 : (64 * (k + 2)) ^ 2 ≤ (2 * 2 ^ (r₀ / 2)) ^ 2 := by
        have hlow := st.hn_lower
        have h4 : 2 * (2 ^ (r₀ / 2)) ^ 2 ≤ (2 * 2 ^ (r₀ / 2)) ^ 2 := by
          rw [mul_pow]; linarith [Nat.zero_le ((2 ^ (r₀ / 2)) ^ 2)]
        exact hlow.trans (h1.trans (h2.trans h4))
      have hle : 64 * (k + 2) ≤ 2 * 2 ^ (r₀ / 2) := by
        by_contra hlt
        push Not at hlt
        have : (2 * 2 ^ (r₀ / 2)) ^ 2 < (64 * (k + 2)) ^ 2 :=
          Nat.pow_lt_pow_left hlt (by norm_num)
        omega
      omega
    have hgeom : ∑ r ∈ Finset.Icc r₀ R, (1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) ≤
        1 / (8 * (k + 2 : ℝ)) := by
      calc
        _ ≤ 4 / ((2 ^ (r₀ / 2) : ℕ) : ℝ) := sum_inv_two_pow_half_le r₀ R
        _ ≤ 4 / (32 * (k + 2 : ℝ)) := by
            gcongr
            exact_mod_cast hj₀
        _ = 1 / (8 * (k + 2 : ℝ)) := by
            have hkpos : (k + 2 : ℝ) ≠ 0 := by positivity
            field_simp
            ring
    have herr : ((Finset.Icc r₀ R).card : ℝ) * ((U : ℝ) / (T : ℝ)) ≤
        1 / (8 * (k + 2 : ℝ)) := by
      rw [hU_div]
      have hcardR : (Finset.Icc r₀ R).card ≤ 4 * v + m₀ + 1 := by
        rw [Nat.card_Icc]; omega
      have hcardR' :
          ((Finset.Icc r₀ R).card : ℝ) ≤ ((m₀ + 5 : ℕ) : ℝ) * (2 ^ v : ℝ) := by
        have h1 : 4 * v + m₀ + 1 ≤ (m₀ + 5) * 2 ^ v := by
          have hv1 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
          nlinarith [hv_le_pow2]
        exact_mod_cast hcardR.trans h1
      have h4split : (4 ^ v : ℝ) = (2 ^ v : ℝ) * (2 ^ v : ℝ) := by
        rw [← mul_pow]; norm_num
      have h2v_ge : (8 * (k + 2) * (m₀ + 5) * C : ℝ) ≤ (2 ^ v : ℝ) := by
        exact_mod_cast hv_err.trans hv_le_pow2.le
      calc
        ((Finset.Icc r₀ R).card : ℝ) * ((C : ℝ) / (4 ^ v : ℝ))
          ≤ (((m₀ + 5 : ℕ) : ℝ) * (2 ^ v : ℝ)) *
              ((C : ℝ) / ((2 ^ v : ℝ) * (2 ^ v : ℝ))) := by
            rw [← h4split]; gcongr
        _ = (((m₀ + 5 : ℕ) : ℝ) * (C : ℝ)) / (2 ^ v : ℝ) := by
            have h2ne : (2 ^ v : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ 1 / (8 * (k + 2 : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast at h2v_ge ⊢
            linarith
    calc
      2 * (k + 2 : ℝ) *
          ∑ r ∈ Finset.Icc r₀ R,
            ∑ t ∈ Finset.Ico T (2 * T), (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ)
        ≤ 2 * (k + 2 : ℝ) *
            ∑ r ∈ Finset.Icc r₀ R,
              ((1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) + (U : ℝ) / (T : ℝ)) * (T : ℝ) := by
          gcongr
          exact hinner _ ‹_›
      _ = 2 * (k + 2 : ℝ) *
            (∑ r ∈ Finset.Icc r₀ R, (1 : ℝ) / ((2 ^ (r / 2) : ℕ) : ℝ) +
              ((Finset.Icc r₀ R).card : ℝ) * ((U : ℝ) / (T : ℝ))) * (T : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 2 * (k + 2 : ℝ) *
            (1 / (8 * (k + 2 : ℝ)) + 1 / (8 * (k + 2 : ℝ))) * (T : ℝ) := by
          gcongr
      _ = (1 / 2 : ℝ) * (T : ℝ) := by
          have hkpos : (k + 2 : ℝ) ≠ 0 := by positivity
          field_simp
          ring
  -- Average of g(t) is < 1, so some t ∈ [T, 2T) has g(t) < 1
  have hsum_g :
      ∑ t ∈ Finset.Ico T (2 * T), g t < ∑ _t ∈ Finset.Ico T (2 * T), (1 : ℝ) := by
    have hcardT : ((Finset.Ico T (2 * T)).card : ℝ) = (T : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (show 2 * T - T = T by omega)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcardT]
    have hsplit : ∑ t ∈ Finset.Ico T (2 * T), g t =
        (∑ t ∈ Finset.Ico T (2 * T), (f₁ t : ℝ)) +
        2 * (k + 2 : ℝ) * ∑ t ∈ Finset.Ico T (2 * T),
          ∑ r ∈ Finset.Icc r₀ R, (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ) := by
      simp only [g, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsplit]
    have hTpos' : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
    linarith
  obtain ⟨t, ht, hgt⟩ := Finset.exists_lt_of_sum_lt hsum_g
  simp only [Finset.mem_Ico] at ht
  have hf₁_zero : f₁ t = 0 := by
    have hdyad_nn : (0 : ℝ) ≤ 2 * (k + 2 : ℝ) *
        ∑ r ∈ Finset.Icc r₀ R, (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hlt1 : (f₁ t : ℝ) < 1 := by dsimp [g] at hgt; linarith
    exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hlt1)
  have hshift_old : ∀ a ∈ st.S, Squarefree (t * M + a) := by
    intro a ha
    by_contra hnsq
    have hmem : a ∈ st.S.filter (fun a ↦ ¬ Squarefree (t * M + a)) :=
      Finset.mem_filter.mpr ⟨ha, hnsq⟩
    have hpos : 0 < f₁ t := Finset.card_pos.mpr ⟨a, hmem⟩
    omega
  let n' : ℕ := t * M
  let S' : Finset ℕ := st.S ∪ ((Finset.Ico st.n n').filter
    (fun a ↦ Squarefree a ∧ Squarefree (n' + a)))
  have hn'_ge_TM : T * M ≤ n' := Nat.mul_le_mul_right M ht.1
  have hn'_lt_2TM : n' < 2 * T * M := Nat.mul_lt_mul_of_pos_right ht.2 hM_pos
  have hn'_ge_kn : (k + 2) * st.n ≤ n' := hT_ge_n.trans hn'_ge_TM
  have hn'_ge_n : st.n ≤ n' :=
    (Nat.le_mul_of_pos_left st.n (by omega : 0 < k + 2)).trans hn'_ge_kn
  refine ⟨⟨n', S', P, hT_ge_lb.trans hn'_ge_TM, ?_, ?_, ?_, hP_k, ?_⟩, hn'_ge_kn, rfl, ?_⟩
  · intro a ha
    simp only [S', Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at ha
    rcases ha with ha | ⟨⟨_, hlt⟩, _⟩
    · exact (st.hS_lt a ha).trans_le hn'_ge_n
    · exact hlt
  · intro a ha
    simp only [S', Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at ha
    rcases ha with ha | ⟨_, hsq, _⟩
    · exact st.hS_sq a ha
    · exact hsq
  · intro a ha
    simp only [S', Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at ha
    rcases ha with ha | ⟨_, _, hsh⟩
    · exact hshift_old a ha
    · exact hsh
  · intro p hp hpr
    exact dvd_mul_of_dvd_right (hM_dvd p hp hpr) t
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    have hrR : r ∈ Finset.Icc r₀ R :=
      Finset.mem_Icc.mpr ⟨hr.1, hr.2.trans (Nat.clog_mono_right 2 hn'_lt_2TM.le)⟩
    have hsingle : (bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤
        ∑ r' ∈ Finset.Icc r₀ R, (bad t r' : ℝ) / ((2 ^ r' : ℕ) : ℝ) :=
      Finset.single_le_sum (f := fun r' ↦ (bad t r' : ℝ) / ((2 ^ r' : ℕ) : ℝ))
        (fun _ _ ↦ by positivity) hrR
    have hmul : 2 * (k + 2 : ℝ) * ((bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ)) ≤ 1 := by
      have hf₁_nn : (0 : ℝ) ≤ (f₁ t : ℝ) := Nat.cast_nonneg (f₁ t)
      have h1 : 2 * (k + 2 : ℝ) * ((bad t r : ℝ) / ((2 ^ r : ℕ) : ℝ)) ≤
          2 * (k + 2 : ℝ) *
            ∑ r' ∈ Finset.Icc r₀ R, (bad t r' : ℝ) / ((2 ^ r' : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsingle (by positivity)
      have hgt' : (f₁ t : ℝ) +
          2 * (k + 2 : ℝ) *
            ∑ r' ∈ Finset.Icc r₀ R, (bad t r' : ℝ) / ((2 ^ r' : ℕ) : ℝ) < 1 := hgt
      linarith
    have h2pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
    have hkpos : (0 : ℝ) < 2 * (k + 2 : ℝ) := by positivity
    have hbad : (bad t r : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) / (2 * (k + 2 : ℝ)) := by
      rw [le_div_iff₀ hkpos]
      have h1 : (2 * (k + 2 : ℝ) * (bad t r : ℝ)) / ((2 ^ r : ℕ) : ℝ) ≤ 1 := by
        rwa [mul_div_assoc]
      have h2 : 2 * (k + 2 : ℝ) * (bad t r : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
        simpa using (div_le_iff₀ h2pos).1 h1
      linarith
    exact hbad.trans_eq (by push_cast; rfl)

private structure Chain where
  st : ∀ k : ℕ, Stage k
  step_le : ∀ k : ℕ, (k + 2) * (st k).n ≤ (st (k + 1)).n
  step_S : ∀ k : ℕ, (st (k + 1)).S = (st k).S ∪
    ((Finset.Ico (st k).n (st (k + 1)).n).filter
      (fun a ↦ Squarefree a ∧ Squarefree ((st (k + 1)).n + a)))
  step_bad : ∀ k : ℕ, ∀ r ∈ Finset.Icc (Nat.clog 2 (st k).n) (Nat.clog 2 (st (k + 1)).n),
    (((Finset.range (2 ^ r)).filter
      (fun a ↦ ∃ p, max (st (k + 1)).P (2 ^ (r / 2)) < p ∧ p.Prime ∧
        p ^ 2 ∣ (st (k + 1)).n + a)).card : ℝ) ≤
      (2 ^ r : ℝ) / (2 * (k + 2 : ℝ))

private noncomputable def buildChain : Chain := by
  let st₀ : Stage 0 :=
    { n := 2 ^ 16 * 9
      S := ∅
      P := 4
      hn_lower := by norm_num
      hS_lt := by simp
      hS_sq := by simp
      hS_shift := by simp
      hP_ge := by norm_num
      hP_dvd := fun p hp hpr ↦ by
        have hcases : p = 2 ∨ p = 3 := by
          have := hpr.two_le
          have h4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hpr (by decide)
          omega
        rcases hcases with rfl | rfl
        · exact ⟨2 ^ 14 * 9, by norm_num⟩
        · exact ⟨2 ^ 16, by norm_num⟩ }
  let next : ∀ {k : ℕ} (s : Stage k),
      { s' : Stage (k + 1) //
        (k + 2) * s.n ≤ s'.n ∧
        s'.S = s.S ∪ ((Finset.Ico s.n s'.n).filter
          (fun a ↦ Squarefree a ∧ Squarefree (s'.n + a))) ∧
        ∀ r ∈ Finset.Icc (Nat.clog 2 s.n) (Nat.clog 2 s'.n),
          (((Finset.range (2 ^ r)).filter
            (fun a ↦ ∃ p, max s'.P (2 ^ (r / 2)) < p ∧ p.Prime ∧
              p ^ 2 ∣ s'.n + a)).card : ℝ) ≤
            (2 ^ r : ℝ) / (2 * (k + 2 : ℝ)) } :=
    fun s ↦ Classical.indefiniteDescription _ (exists_next_stage s)
  let seq : ∀ k : ℕ, Stage k := Nat.rec st₀ (fun _ s ↦ (next s).1)
  exact
    { st := seq
      step_le := fun k ↦ (next (seq k)).2.1
      step_S := fun k ↦ (next (seq k)).2.2.1
      step_bad := fun k ↦ (next (seq k)).2.2.2 }

/-! ### Properties of the constructed set `S = ⋃ k, S_k` -/

private theorem chain_n_pos (ch : Chain) (k : ℕ) : 0 < (ch.st k).n := by
  have h := (ch.st k).hn_lower
  exact lt_of_lt_of_le (by positivity) h

private theorem chain_n_strictMono (ch : Chain) : StrictMono (fun k ↦ (ch.st k).n) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h1 := ch.step_le k
  have h2 := chain_n_pos ch k
  nlinarith

private theorem chain_S_mono (ch : Chain) {j k : ℕ} (hjk : j ≤ k) :
    (ch.st j).S ⊆ (ch.st k).S := by
  induction k, hjk using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ m _ ih =>
    rw [ch.step_S m]
    exact ih.trans Finset.subset_union_left

private theorem chain_mem_iff (ch : Chain) (k a : ℕ) (ha : a < (ch.st k).n) :
    a ∈ (⋃ m, ((ch.st m).S : Set ℕ)) ↔ a ∈ (ch.st k).S := by
  simp only [Set.mem_iUnion, Finset.mem_coe]
  constructor
  · rintro ⟨m, hm⟩
    rcases le_total m k with hmk | hkm
    · exact chain_S_mono ch hmk hm
    · induction m, hkm using Nat.le_induction with
      | base => exact hm
      | succ j hkj ih =>
        rw [ch.step_S j, Finset.mem_union] at hm
        rcases hm with hj | hnew
        · exact ih hj
        · simp only [Finset.mem_filter, Finset.mem_Ico] at hnew
          have hle : (ch.st k).n ≤ (ch.st j).n := (chain_n_strictMono ch).monotone hkj
          omega
  · intro hk
    exact ⟨k, hk⟩

private theorem chain_deleted_interval_le (ch : Chain) (j x : ℕ)
    (hx_lo : (ch.st j).n ≤ x) (hx_hi : x ≤ (ch.st (j + 1)).n) :
    (((Finset.Ico (ch.st j).n x).filter
        (fun a ↦ Squarefree a ∧ a ∉ (⋃ m, ((ch.st m).S : Set ℕ)))).card : ℝ) ≤
      (x : ℝ) / (4 * (j + 2 : ℝ)) + (Nat.sqrt (2 * x) : ℝ) + (x : ℝ) / (j + 2 : ℝ) := by
  let r : ℕ := Nat.clog 2 x
  have hx_pos : 0 < x := (chain_n_pos ch j).trans_le hx_lo
  have h2r_ge : x ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) x
  have h2r_lt : 2 ^ r < 2 * x := by
    by_cases hr0 : r = 0
    · rw [hr0]; omega
    · have hx1 : 1 < x := by
        have hlow := (ch.st j).hn_lower
        have h1 : 1 < (64 * (j + 2)) ^ 2 := by
          have : 2 ≤ 64 * (j + 2) := by omega
          nlinarith
        omega
      have hlt : 2 ^ (r - 1) < x := Nat.pow_pred_clog_lt_self (b := 2) hx1
      have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  have hr_mem : r ∈ Finset.Icc (Nat.clog 2 (ch.st j).n) (Nat.clog 2 (ch.st (j + 1)).n) :=
    Finset.mem_Icc.mpr ⟨Nat.clog_mono_right 2 hx_lo, Nat.clog_mono_right 2 hx_hi⟩
  let P := (ch.st (j + 1)).P
  let n' := (ch.st (j + 1)).n
  let B := max P (2 ^ (r / 2))
  have hP_ge : 4 * (j + 2) ≤ P := (ch.st (j + 1)).hP_ge
  have hP1 : 1 ≤ P := by omega
  have hsub : (Finset.Ico (ch.st j).n x).filter
        (fun a ↦ Squarefree a ∧ a ∉ (⋃ m, ((ch.st m).S : Set ℕ))) ⊆
      ((Finset.range x).filter
        (fun a ↦ ∃ d, P < d ∧ d ≤ 2 ^ (r / 2) ∧ d ^ 2 ∣ n' + a)) ∪
      ((Finset.range (2 ^ r)).filter
        (fun a ↦ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ n' + a)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha
    have ha_lt_n' : a < n' := ha.1.2.trans_le hx_hi
    have hnotS' : a ∉ (ch.st (j + 1)).S := by
      rw [← chain_mem_iff ch (j + 1) a ha_lt_n']
      exact ha.2.2
    have hnsq : ¬ Squarefree (n' + a) := by
      intro hsq'
      apply hnotS'
      rw [ch.step_S j, Finset.mem_union]
      exact Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨ha.1.1, ha_lt_n'⟩, ha.2.1, hsq'⟩)
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    rcases hnsq with ⟨p, hp, hdvd⟩
    have hp2 : p ^ 2 ∣ n' + a := by simpa [pow_two] using hdvd
    have hPp : P < p := by
      by_contra hle
      push Not at hle
      have hdivn : p ^ 2 ∣ n' := (ch.st (j + 1)).hP_dvd p hle hp
      have hdiva : p ^ 2 ∣ a := (Nat.dvd_add_right hdivn).mp hp2
      exact Nat.squarefree_iff_prime_squarefree.mp ha.2.1 p hp (by simpa [pow_two] using hdiva)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    by_cases hpB : B < p
    · exact Or.inr ⟨ha.1.2.trans_le h2r_ge, p, hpB, hp, hp2⟩
    · refine Or.inl ⟨ha.1.2, p, hPp, ?_, hp2⟩
      dsimp [B] at hpB
      omega
  have h1 : (((Finset.Ico (ch.st j).n x).filter
        (fun a ↦ Squarefree a ∧ a ∉ (⋃ m, ((ch.st m).S : Set ℕ)))).card : ℝ) ≤
      (((Finset.range x).filter
        (fun a ↦ ∃ d, P < d ∧ d ≤ 2 ^ (r / 2) ∧ d ^ 2 ∣ n' + a)).card : ℝ) +
      (((Finset.range (2 ^ r)).filter
        (fun a ↦ ∃ p, B < p ∧ p.Prime ∧ p ^ 2 ∣ n' + a)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := card_range_large_sq_le n' x P (2 ^ (r / 2)) hP1
  have h3 := ch.step_bad j r hr_mem
  have hsqrt : 2 ^ (r / 2) ≤ Nat.sqrt (2 * x) := by
    rw [Nat.le_sqrt]
    have hsq : 2 ^ (r / 2) * 2 ^ (r / 2) ≤ 2 ^ r := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdivP : (x : ℝ) / (P : ℝ) ≤ (x : ℝ) / (4 * (j + 2 : ℝ)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast hP_ge
  have hdiv2r : (2 ^ r : ℝ) / (2 * (j + 2 : ℝ)) ≤ (x : ℝ) / (j + 2 : ℝ) := by
    have h2r_le' : (2 ^ r : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast h2r_lt.le
    calc
      (2 ^ r : ℝ) / (2 * (j + 2 : ℝ)) ≤ (2 * (x : ℝ)) / (2 * (j + 2 : ℝ)) := by gcongr
      _ = (x : ℝ) / (j + 2 : ℝ) := by field_simp
  have hsqrt' : ((2 ^ (r / 2) : ℕ) : ℝ) ≤ (Nat.sqrt (2 * x) : ℝ) := by exact_mod_cast hsqrt
  linarith

private theorem chain_deleted_tendsto_zero (ch : Chain) :
    Tendsto (fun x : ℕ ↦
      (((Finset.range x).filter
        (fun a ↦ Squarefree a ∧
          a ∉ (⋃ m, ((ch.st m).S : Set ℕ)))).card : ℝ) / (x : ℝ))
      atTop (𝓝 0) := by
  let S : Set ℕ := ⋃ m, ((ch.st m).S : Set ℕ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε)
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (32 / ε ^ 2)
  refine ⟨max (ch.st (K + 1)).n (max X₀ 1), fun x hx ↦ ?_⟩
  have hx_K : (ch.st (K + 1)).n ≤ x := (le_max_left _ _).trans hx
  have hx_X0 : X₀ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_pos : 0 < x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  -- Find the unique k ≥ K + 1 with n_k ≤ x < n_{k+1}
  have hex : ∃ m, x < (ch.st m).n := by
    obtain ⟨m, hm⟩ := (chain_n_strictMono ch).tendsto_atTop.eventually (eventually_gt_atTop x)
      |>.exists
    exact ⟨m, hm⟩
  let m₀ := Nat.find hex
  have hm₀_gt : x < (ch.st m₀).n := Nat.find_spec hex
  have hm₀_ge : K + 2 ≤ m₀ := by
    by_contra hlt
    push Not at hlt
    have hle : (ch.st m₀).n ≤ (ch.st (K + 1)).n :=
      (chain_n_strictMono ch).monotone (by omega)
    omega
  let k : ℕ := m₀ - 1
  have hk_ge : K + 1 ≤ k := by omega
  have hk_lo : (ch.st k).n ≤ x := by
    have hnot : ¬ x < (ch.st k).n := Nat.find_min hex (by omega)
    omega
  have hk_hi : x < (ch.st (k + 1)).n := by
    have : k + 1 = m₀ := by omega
    rwa [this]
  -- Split [0, x) into [0, n_{k-1}), [n_{k-1}, n_k), [n_k, x)
  have hsub : (Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S) ⊆
      Finset.range (ch.st (k - 1)).n ∪
      (Finset.Ico (ch.st (k - 1)).n (ch.st k).n).filter (fun a ↦ Squarefree a ∧ a ∉ S) ∪
      (Finset.Ico (ch.st k).n x).filter (fun a ↦ Squarefree a ∧ a ∉ S) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
    by_cases h1 : a < (ch.st (k - 1)).n
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : a < (ch.st k).n
      · exact Or.inl (Or.inr ⟨⟨by omega, h2⟩, ha.2⟩)
      · exact Or.inr ⟨⟨by omega, ha.1⟩, ha.2⟩
  have hcard : (((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) ≤
      ((ch.st (k - 1)).n : ℝ) +
      (((Finset.Ico (ch.st (k - 1)).n (ch.st k).n).filter
        (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) +
      (((Finset.Ico (ch.st k).n x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) := by
    have hnat : ((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card ≤
        (ch.st (k - 1)).n +
        ((Finset.Ico (ch.st (k - 1)).n (ch.st k).n).filter
          (fun a ↦ Squarefree a ∧ a ∉ S)).card +
        ((Finset.Ico (ch.st k).n x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card := by
      calc
        _ ≤ (Finset.range (ch.st (k - 1)).n ∪
              (Finset.Ico (ch.st (k - 1)).n (ch.st k).n).filter
                (fun a ↦ Squarefree a ∧ a ∉ S) ∪
              (Finset.Ico (ch.st k).n x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card :=
          Finset.card_le_card hsub
        _ ≤ (Finset.range (ch.st (k - 1)).n ∪
              (Finset.Ico (ch.st (k - 1)).n (ch.st k).n).filter
                (fun a ↦ Squarefree a ∧ a ∉ S)).card +
              ((Finset.Ico (ch.st k).n x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card :=
          Finset.card_union_le _ _
        _ ≤ _ := by
          gcongr
          exact (Finset.card_union_le _ _).trans (by simp)
    exact_mod_cast hnat
  have hk1 : (k - 1) + 1 = k := by omega
  have hpiece1 : ((ch.st (k - 1)).n : ℝ) ≤ (x : ℝ) / (k + 1 : ℝ) := by
    have hstep := ch.step_le (k - 1)
    rw [hk1] at hstep
    have h1 : (k + 1) * (ch.st (k - 1)).n ≤ x := by
      have : (k - 1) + 2 = k + 1 := by omega
      rw [this] at hstep
      exact hstep.trans hk_lo
    rw [le_div_iff₀ (by positivity)]
    have h1' : ((k + 1 : ℝ) * ((ch.st (k - 1)).n : ℝ)) ≤ (x : ℝ) := by exact_mod_cast h1
    linarith
  have hpiece2 : (((Finset.Ico (ch.st (k - 1)).n (ch.st k).n).filter
        (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) ≤
      (x : ℝ) / (4 * (k + 1 : ℝ)) + (Nat.sqrt (2 * x) : ℝ) + (x : ℝ) / (k + 1 : ℝ) := by
    have h := chain_deleted_interval_le ch (k - 1) (ch.st k).n
      ((chain_n_strictMono ch).monotone (by omega)) (by rw [hk1])
    have hk_eq : ((k - 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 := by
      have : k - 1 + 2 = k + 1 := by omega
      exact_mod_cast this
    rw [hk_eq] at h
    have hnk_le : ((ch.st k).n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hk_lo
    have hsq_le : (Nat.sqrt (2 * (ch.st k).n) : ℝ) ≤ (Nat.sqrt (2 * x) : ℝ) := by
      exact_mod_cast Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 hk_lo)
    have hdiv1 : ((ch.st k).n : ℝ) / (4 * (k + 1 : ℝ)) ≤ (x : ℝ) / (4 * (k + 1 : ℝ)) := by
      gcongr
    have hdiv2 : ((ch.st k).n : ℝ) / (k + 1 : ℝ) ≤ (x : ℝ) / (k + 1 : ℝ) := by gcongr
    linarith
  have hpiece3 : (((Finset.Ico (ch.st k).n x).filter
        (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) ≤
      (x : ℝ) / (4 * (k + 1 : ℝ)) + (Nat.sqrt (2 * x) : ℝ) + (x : ℝ) / (k + 1 : ℝ) := by
    have h := chain_deleted_interval_le ch k x hk_lo hk_hi.le
    have hdiv1 : (x : ℝ) / (4 * (k + 2 : ℝ)) ≤ (x : ℝ) / (4 * (k + 1 : ℝ)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    have hdiv2 : (x : ℝ) / (k + 2 : ℝ) ≤ (x : ℝ) / (k + 1 : ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    linarith
  have htot : (((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) ≤
      4 * ((x : ℝ) / (k + 1 : ℝ)) + 2 * (Nat.sqrt (2 * x) : ℝ) := by
    have hpos : (0 : ℝ) ≤ (x : ℝ) / (k + 1 : ℝ) := by positivity
    have hquarter : (x : ℝ) / (4 * (k + 1 : ℝ)) =
        (1 / 4 : ℝ) * ((x : ℝ) / (k + 1 : ℝ)) := by
      have hk1pos : (k + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have hratio :
      (((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) / (x : ℝ) ≤
      4 / (k + 1 : ℝ) + 2 * (Nat.sqrt (2 * x) : ℝ) / (x : ℝ) := by
    have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
    rw [div_le_iff₀ hx']
    have hcalc : (4 / (k + 1 : ℝ) + 2 * (Nat.sqrt (2 * x) : ℝ) / (x : ℝ)) * (x : ℝ) =
        4 * ((x : ℝ) / (k + 1 : ℝ)) + 2 * (Nat.sqrt (2 * x) : ℝ) := by
      field_simp
    linarith
  have hterm1 : 4 / (k + 1 : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hk' : (K : ℝ) < (k + 1 : ℝ) := by exact_mod_cast (show K < k + 1 by omega)
    have h1 : 8 / ε < (k + 1 : ℝ) := hK.trans hk'
    have h2 : 8 < (k + 1 : ℝ) * ε := (div_lt_iff₀ hε).1 h1
    linarith
  have hterm2 : 2 * (Nat.sqrt (2 * x) : ℝ) / (x : ℝ) < ε / 2 := by
    have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
    rw [div_lt_iff₀ hx']
    have hsq : ((Nat.sqrt (2 * x) : ℝ)) ^ 2 ≤ 2 * (x : ℝ) := by
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le (2 * x) : (Nat.sqrt (2 * x)) ^ 2 ≤ 2 * x)
    have hX : 32 / ε ^ 2 < (x : ℝ) := hX₀.trans_le (by exact_mod_cast hx_X0)
    have hX' : 32 < (x : ℝ) * ε ^ 2 := (div_lt_iff₀ (by positivity)).1 hX
    have hsq2 : (2 * (Nat.sqrt (2 * x) : ℝ)) ^ 2 < (ε / 2 * (x : ℝ)) ^ 2 := by
      nlinarith
    nlinarith [show (0 : ℝ) ≤ 2 * (Nat.sqrt (2 * x) : ℝ) by positivity,
      show (0 : ℝ) ≤ ε / 2 * (x : ℝ) by positivity]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

private theorem chain_liminf_ge (ch : Chain) :
    6 / Real.pi ^ 2 ≤
      liminf (fun x : ℕ ↦
        (((Finset.range x).filter
          (fun a ↦ a ∈ (⋃ m, ((ch.st m).S : Set ℕ)))).card : ℝ) / (x : ℝ)) atTop := by
  classical
  let S : Set ℕ := ⋃ m, ((ch.st m).S : Set ℕ)
  let f : ℕ → ℝ :=
    fun x ↦ (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) / (x : ℝ)
  have hf_le : ∀ x : ℕ, f x ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · simp [f, hx]
    · dsimp [f]
      rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hx)]
      exact_mod_cast (Finset.card_filter_le (Finset.range x) _).trans (by simp)
  have hf_cobdd : IsCoboundedUnder (· ≥ ·) atTop f :=
    isCoboundedUnder_ge_of_le atTop (x := 1) hf_le
  -- First show that for every B ≥ 1, the liminf is ≥ (∏_{p ≤ B} (1 - 1/p^2)) - 1/B
  have hforB : ∀ B : ℕ, 1 ≤ B →
      (∏ p ∈ primesUpTo B, (1 - 1 / (p : ℝ) ^ 2)) - 1 / (B : ℝ) ≤ liminf f atTop := by
    intro B hB
    let s := primesUpTo B
    let M : ℕ := ∏ p ∈ s, (p : ℕ) ^ 2
    let C : ℕ := ∏ p ∈ s, ((p : ℕ) ^ 2 - 1)
    have hM : 0 < M := Finset.prod_pos fun p _ ↦ pow_pos p.prop.pos _
    have hCM : (C : ℝ) / (M : ℝ) = ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2) := by
      dsimp [C, M]
      simp only [Nat.cast_prod, Nat.cast_pow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hp₁ : 1 ≤ (p : ℕ) ^ 2 := Nat.succ_le_of_lt (pow_pos p.prop.pos _)
      have hp₀ : ((p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
      rw [Nat.cast_sub hp₁, Nat.cast_pow, Nat.cast_one, sub_div, div_self (pow_ne_zero _ hp₀)]
    let del : ℕ → ℝ := fun x ↦
      (((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) / (x : ℝ)
    let g : ℕ → ℝ := fun x ↦
      (C : ℝ) / (M : ℝ) - 1 / (B : ℝ) - del x -
      ((C : ℝ) + (Nat.sqrt x : ℝ) + 1) / (x : ℝ)
    have hg_tendsto : Tendsto g atTop (𝓝 ((C : ℝ) / (M : ℝ) - 1 / (B : ℝ))) := by
      have hdel := chain_deleted_tendsto_zero ch
      have hsqrt_zero : Tendsto (fun x : ℕ ↦ ((C : ℝ) + (Nat.sqrt x : ℝ) + 1) / (x : ℝ))
          atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨X₁, hX₁⟩ := exists_nat_gt (2 * ((C : ℝ) + 1) / ε)
        obtain ⟨X₂, hX₂⟩ := exists_nat_gt (4 / ε ^ 2)
        refine ⟨max X₁ (max X₂ 1), fun x hx ↦ ?_⟩
        have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
        have hx2 : X₂ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
        have hxpos : 0 < x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
        have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxpos
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        rw [div_lt_iff₀ hx']
        have hpart1 : (C : ℝ) + 1 < ε / 2 * (x : ℝ) := by
          have h1 : 2 * ((C : ℝ) + 1) / ε < (x : ℝ) := hX₁.trans_le (by exact_mod_cast hx1)
          have h2 : 2 * ((C : ℝ) + 1) < (x : ℝ) * ε := (div_lt_iff₀ hε).1 h1
          linarith
        have hpart2 : (Nat.sqrt x : ℝ) < ε / 2 * (x : ℝ) := by
          have hsq : ((Nat.sqrt x : ℝ)) ^ 2 ≤ (x : ℝ) := by
            exact_mod_cast (by simpa [sq] using Nat.sqrt_le x : (Nat.sqrt x) ^ 2 ≤ x)
          have h1 : 4 / ε ^ 2 < (x : ℝ) := hX₂.trans_le (by exact_mod_cast hx2)
          have h2 : 4 < (x : ℝ) * ε ^ 2 := (div_lt_iff₀ (by positivity)).1 h1
          nlinarith [show (0 : ℝ) ≤ (Nat.sqrt x : ℝ) by positivity,
            show (0 : ℝ) ≤ ε / 2 * (x : ℝ) by positivity]
        linarith
      simpa only [sub_zero] using
        ((tendsto_const_nhds.sub hdel).sub hsqrt_zero)
    have hle_ev : ∀ᶠ x : ℕ in atTop, g x ≤ f x := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
      have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      have hsq_split : ((Finset.range x).filter Squarefree).card ≤
          ((Finset.range x).filter (fun a ↦ a ∈ S)).card +
          ((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card := by
        have hsub : (Finset.range x).filter Squarefree ⊆
            ((Finset.range x).filter (fun a ↦ a ∈ S)) ∪
            ((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)) := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_range] at ha
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
          by_cases haS : a ∈ S
          · exact Or.inl ⟨ha.1, haS⟩
          · exact Or.inr ⟨ha.1, ha.2, haS⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hsq_ge := card_squarefree_ge B x hB
      have hquot : (x : ℝ) / (M : ℝ) - 1 ≤ ((x / M : ℕ) : ℝ) := by
        have h1 : x < (x / M + 1) * M := by
          have := Nat.mod_lt x hM
          have := Nat.div_add_mod x M
          nlinarith
        have h1' : (x : ℝ) ≤ (((x / M : ℕ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast h1.le
        have h2 : (x : ℝ) / (M : ℝ) ≤ ((x / M : ℕ) : ℝ) + 1 :=
          (div_le_iff₀ (by exact_mod_cast hM)).2 h1'
        linarith
      have hmul : ((x : ℝ) / (M : ℝ) - 1) * (C : ℝ) ≤ ((x / M : ℕ) : ℝ) * (C : ℝ) :=
        mul_le_mul_of_nonneg_right hquot (by positivity)
      have hsq_split' : (((Finset.range x).filter Squarefree).card : ℝ) ≤
          (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) +
          (((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) := by
        exact_mod_cast hsq_split
      have hcomb : (x : ℝ) * ((C : ℝ) / (M : ℝ)) - (C : ℝ) - (x : ℝ) / (B : ℝ) -
          (Nat.sqrt x : ℝ) - 1 ≤
          (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) +
          (((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) := by
        have hmul_eq : ((x : ℝ) / (M : ℝ) - 1) * (C : ℝ) =
            (x : ℝ) * ((C : ℝ) / (M : ℝ)) - (C : ℝ) := by
          ring
        have hcast_eq : (((x / M) * C : ℕ) : ℝ) = ((x / M : ℕ) : ℝ) * (C : ℝ) := by
          push_cast; rfl
        linarith
      dsimp [g, f, del]
      rw [le_div_iff₀ hx']
      have hsimp : ((C : ℝ) / (M : ℝ) - 1 / (B : ℝ) -
            (((Finset.range x).filter
              (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) / (x : ℝ) -
            ((C : ℝ) + (Nat.sqrt x : ℝ) + 1) / (x : ℝ)) * (x : ℝ) =
          (x : ℝ) * ((C : ℝ) / (M : ℝ)) - (C : ℝ) - (x : ℝ) / (B : ℝ) -
            (Nat.sqrt x : ℝ) - 1 -
            (((Finset.range x).filter (fun a ↦ Squarefree a ∧ a ∉ S)).card : ℝ) := by
        field_simp
        ring
      linarith
    rw [← hCM, ← hg_tendsto.liminf_eq]
    exact liminf_le_liminf hle_ev hg_tendsto.isBoundedUnder_ge hf_cobdd
  -- Let B → ∞ using tendsto_prime_square_product
  have hprimes_tendsto : Tendsto primesUpTo atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨(s.image (fun p : Nat.Primes ↦ (p : ℕ))).sup id, fun B hB p hp ↦ ?_⟩
    rw [mem_primesUpTo]
    exact (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hp)).trans hB
  have hlim :
      Tendsto (fun B : ℕ ↦ (∏ p ∈ primesUpTo B, (1 - 1 / (p : ℝ) ^ 2)) - 1 / (B : ℝ))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
    simpa only [Function.comp_def, sub_zero] using
      (tendsto_prime_square_product.comp hprimes_tendsto).sub
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun B hB ↦ hforB B hB⟩)

/-! ### Main theorem -/

/--
Resolved true: All four formalized targets are proved by van Doorn and Tao (arXiv:2512.01087,
Theorems 1-3): every sequence with property P has density zero (densityZeroOfP), with the
density allowed to tend to zero arbitrarily slowly (arbitrarilySlowP); every sequence with
property Q has upper density at most 6/π^2 (upperDensityQ); and a squarefree sequence with
property Q has density exactly 6/π^2 (sharpDensityQ). erdosproblems.com/1102 (checked
2026-10-22) lists the problem as solved; whether 2^n ± 1 or n! ± 1 have property P is open there
and is not formalized (see gaps). This target holds: Theorem 3: there is an infinite sequence of
squarefree numbers with property Q and natural density 6/pi^2, i.e. a_j / j -> pi^2/6. Source:
van Doorn and Tao [vDTa25] (growth rates for P and Q), per erdosproblems.com/1102,
https://www.erdosproblems.com/1102; W. van Doorn and T. Tao, Growth rates of sequences governed
by the squarefree properties of its translates, arXiv:2512.01087 (2025),
https://arxiv.org/abs/2512.01087. Moved from `OpenConjectures/NumberTheory/ErdosProblem1102`.
-/
public theorem sharpDensityQ_holds : sharpDensityQ := by
  classical
  let ch := buildChain
  let S : Set ℕ := ⋃ m, ((ch.st m).S : Set ℕ)
  have hliminf := chain_liminf_ge ch
  have hS_inf : S.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    have hcard_le : ∀ x : ℕ, ((Finset.range x).filter (fun a ↦ a ∈ S)).card ≤ M + 1 := by
      intro x
      have hsub : (Finset.range x).filter (fun a ↦ a ∈ S) ⊆ Finset.range (M + 1) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
        exact Nat.lt_succ_of_le (hM ha.2)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hzero : Tendsto (fun x : ℕ ↦
        (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun x ↦ ?_)
        (tendsto_const_div_atTop_nhds_zero_nat ((M + 1 : ℕ) : ℝ))
      by_cases hx : x = 0
      · simp [hx]
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le x) (by positivity)
    rw [hzero.liminf_eq] at hliminf
    have hpos : (0 : ℝ) < 6 / Real.pi ^ 2 := by positivity
    linarith
  let A : ℕ → ℕ := Nat.nth (· ∈ S)
  have hA_mono : StrictMono A := Nat.nth_strictMono hS_inf
  have hA_mem : ∀ j, A j ∈ S := fun j ↦ Nat.nth_mem_of_infinite hS_inf j
  have hA_range : Set.range A = S := Nat.range_nth_of_infinite hS_inf
  have hA_sq : ∀ j, Squarefree (A j) := by
    intro j
    rcases Set.mem_iUnion.mp (hA_mem j) with ⟨m, hm⟩
    exact (ch.st m).hS_sq (A j) hm
  have hQ : HasPropertyQ (Set.range A) := by
    rw [hA_range]
    refine Set.Infinite.mono (s := Set.range (fun k : ℕ ↦ (ch.st k).n)) ?_
      (Set.infinite_range_of_injective (chain_n_strictMono ch).injective)
    rintro _ ⟨k, rfl⟩ a ha hlt
    have hk : a ∈ (ch.st k).S := (chain_mem_iff ch k a hlt).mp ha
    exact (ch.st k).hS_shift a hk
  refine ⟨A, hA_mono, hA_sq, hQ, ?_⟩
  have hlimsup : limsup (fun j : ℕ ↦ (j / A j : ℝ)) atTop ≤ 6 / Real.pi ^ 2 :=
    upperDensityQ_holds A hA_mono hQ
  have hratio_eq : ∀ j : ℕ, (j / A j : ℝ) =
      (((Finset.range (A j)).filter (fun a ↦ a ∈ S)).card : ℝ) / (A j : ℝ) := by
    intro j
    have hcnt : ((Finset.range (A j)).filter (fun a ↦ a ∈ S)).card = j := by
      rw [← Nat.count_eq_card_filter_range]
      exact Nat.count_nth_of_infinite hS_inf j
    rw [hcnt]
  have hliminf_A : 6 / Real.pi ^ 2 ≤ liminf (fun j : ℕ ↦ (j / A j : ℝ)) atTop := by
    have hcomp : (fun j : ℕ ↦ (j / A j : ℝ)) =
        (fun x : ℕ ↦
          (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) / (x : ℝ)) ∘ A := by
      ext j; exact hratio_eq j
    rw [hcomp]
    have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop
        (fun x : ℕ ↦ (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) / (x : ℝ)) :=
      isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩
    have hcobdd_ge : IsCoboundedUnder (· ≥ ·) (map A atTop)
        (fun x : ℕ ↦ (((Finset.range x).filter (fun a ↦ a ∈ S)).card : ℝ) / (x : ℝ)) :=
      isCoboundedUnder_ge_of_le (map A atTop) (x := 1) fun x ↦ by
        by_cases hx : x = 0
        · simp [hx]
        · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hx)]
          exact_mod_cast (Finset.card_filter_le (Finset.range x) _).trans (by simp)
    exact hliminf.trans (hA_mono.tendsto_atTop.liminf_le_liminf_comp hcobdd_ge hbdd_ge)
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun j : ℕ ↦ (j / A j : ℝ)) := by
    refine isBoundedUnder_of ⟨1, fun j ↦ ?_⟩
    by_cases hj : j = 0
    · simp [hj]
    · have hAj : (j : ℝ) ≤ (A j : ℝ) := by exact_mod_cast hA_mono.id_le j
      have hpos : (0 : ℝ) < (A j : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero hj).trans_le (hA_mono.id_le j)
      exact (div_le_one hpos).2 hAj
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun j : ℕ ↦ (j / A j : ℝ)) :=
    isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩
  exact tendsto_of_le_liminf_of_limsup_le hliminf_A hlimsup hbdd_le hbdd_ge

end MathlibExt.NumberTheory.ErdosProblem1102Wanted
