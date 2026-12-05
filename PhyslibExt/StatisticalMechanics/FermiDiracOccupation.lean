/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.FiniteEnsembles
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Fermi–Dirac occupation of independent modes

## i. Overview

The finite grand-canonical Boltzmann weight splits into one factor per mode. We sum over all
configurations to obtain the partition function and the probability of occupation of a single
mode, and differentiate the finite log partition function at fixed inverse temperature.
-/

open Filter Topology

namespace WantedExt.Physics

open Real

-- Rewrite the one-mode occupation in terms of the occupied state's Boltzmann weight.
private lemma occupation_eq_weight_ratio (t : ℝ) :
    1 / (exp t + 1) = exp (-t) / (1 + exp (-t)) := by
  have he := exp_pos t
  rw [exp_neg]
  field_simp

-- Restrict the product law by changing only the factor at the observed mode.
private lemma sum_prod_on_occupied_mode {K : Type*} [Fintype K] [DecidableEq K]
    (q : K → Fin 2 → ℝ) (hq : ∀ i, ∑ b, q i b = 1) (k : K) :
    ∑ n ∈ Finset.univ.filter (fun n : K → Fin 2 => n k = 1), ∏ i, q i (n i) = q k 1 := by
  let r : K → Fin 2 → ℝ := fun i b => if i = k ∧ b ≠ 1 then 0 else q i b
  calc
    _ = ∑ n : K → Fin 2, ∏ i, r i (n i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hn : n k = 1
      · rw [ite_eq_left hn]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i = k
        · subst i
          simp [r, hn]
        · simp [r, hi]
      · rw [ite_eq_right hn]
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [r, hn])).symm
    _ = ∏ i, ∑ b, r i b := (Fintype.prod_sum r).symm
    _ = ∑ b, r k b := Finset.prod_eq_single_of_mem k (Finset.mem_univ k) (by
      intro i _ hi
      simpa only [r, hi, false_and, ite_false] using hq i)
    _ = q k 1 := by rw [Fin.sum_univ_two]; simp [r]

private lemma hasDerivAt_log_mode (e β μ : ℝ) :
    HasDerivAt (fun m => log (1 + exp (-β * (e - m))))
      (β * (1 / (exp (β * (e - μ)) + 1))) μ := by
  have hlin : HasDerivAt (fun m => -β * (e - m)) β μ := by
    simpa using ((hasDerivAt_id μ).const_sub e).const_mul (-β)
  refine ((hlin.exp.const_add 1).log (by positivity)).congr_deriv ?_
  rw [occupation_eq_weight_ratio, ← neg_mul]
  ring

private lemma hasDerivAt_occupation (β μ x : ℝ) :
    let f : ℝ → ℝ := fun y => 1 / (exp (β * (y - μ)) + 1)
    HasDerivAt f (-β * (f x * (1 - f x))) x := by
  intro f
  have hlin : HasDerivAt (fun y => β * (y - μ)) β x := by
    simpa using ((hasDerivAt_id x).sub_const μ).const_mul β
  have hden : 0 < exp (β * (x - μ)) + 1 := by positivity
  have hinv := (hlin.exp.add_const 1).inv hden.ne'
  have h : HasDerivAt f (-(exp (β * (x - μ)) * β) / (exp (β * (x - μ)) + 1) ^ 2) x := by
    simpa only [f, one_div, Pi.inv_def] using hinv
  refine h.congr_deriv ?_
  dsimp only [f]
  field_simp
  ring

/-- Let `K` be a finite set of one-particle modes with energies `ε : K → ℝ`, let `β > 0` and
`μ : ℝ`. A configuration is `n : K → Fin 2`, with `n k` the occupation of mode `k`, particle number
`N n = ∑ k, n k` and energy `E n = ∑ k, n k * ε k`. Put `w n = exp (-β * (E n - μ * N n))`,
`Ξ = ∑ n, w n` and `P n = w n / Ξ`, that is, `Ξ` and `P` are the partition function
`Chemistry.FiniteEnsembles.partitionFunction` and the Boltzmann probabilities
`Chemistry.FiniteEnsembles.boltzmannProb` of the energy `E n - μ * N n` at inverse temperature `β`,
and let the Fermi–Dirac function be
`f ε = 1 / (exp (β * (ε - μ)) + 1)`. Then:

1. `Ξ = ∏ k, (1 + exp (-β * (ε k - μ)))`;
2. the occupations are independent under `P`, each equal to one with probability `f (ε k)`:
   `P n = ∏ k, (if n k = 1 then f (ε k) else 1 - f (ε k))` for every `n`, and the probability that
   `n k = 1` is `f (ε k)`;
3. `⟨N⟩ = ∑ k, f (ε k) = β⁻¹ * d/dμ (log Ξ)`, `⟨E⟩ = ∑ k, ε k * f (ε k)`, and
   `Var (n k) = f (ε k) * (1 - f (ε k)) = -β⁻¹ * f' (ε k)`, with `f'` the derivative of `f` in `ε`;
4. `0 < f < 1`, `f μ = 1 / 2`, `f` is strictly decreasing, and as `β → ∞` with `μ` fixed,
   `f ε → 1` for `ε < μ` and `f ε → 0` for `ε > μ`.

The averages are `P`-expectations. That at most one particle occupies a mode is the exclusion
principle. Whether a real gas behaves this way is an empirical question that the statement does not
address.

Source: "Fermi–Dirac statistics", Wikipedia, section "Grand canonical ensemble" (revision
1383119416). The originals, E. Fermi, *Zur Quantelung des idealen einatomigen Gases*, Zeitschrift
für Physik 36 (1926), 902–912, and P. A. M. Dirac, *On the theory of quantum mechanics*, Proceedings
of the Royal Society A 112 (1926), 661–677, are cited for attribution only and were not
consulted. -/
public theorem fermiDirac_occupation {K : Type*} [Fintype K] [DecidableEq K]
    (ε : K → ℝ) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    let N : (K → Fin 2) → ℝ := fun n => ∑ k, ((n k : ℕ) : ℝ)
    let E : (K → Fin 2) → ℝ := fun n => ∑ k, ((n k : ℕ) : ℝ) * ε k
    let Ξ : ℝ → ℝ := fun μ' =>
      Chemistry.FiniteEnsembles.partitionFunction (fun n => E n - μ' * N n) β
    let P : (K → Fin 2) → ℝ :=
      Chemistry.FiniteEnsembles.boltzmannProb (fun n => E n - μ * N n) β
    let f : ℝ → ℝ := fun x => 1 / (exp (β * (x - μ)) + 1)
    Ξ μ = ∏ k, (1 + exp (-β * (ε k - μ))) ∧
    ((∀ n, P n = ∏ k, if n k = 1 then f (ε k) else 1 - f (ε k)) ∧
      ∀ k, ∑ n ∈ Finset.univ.filter (fun n : K → Fin 2 => n k = 1), P n = f (ε k)) ∧
    (∑ n, P n * N n = ∑ k, f (ε k) ∧ ∑ k, f (ε k) = β⁻¹ * deriv (fun μ' => log (Ξ μ')) μ ∧
      ∑ n, P n * E n = ∑ k, ε k * f (ε k) ∧
      ∀ k, ∑ n, P n * ((n k : ℕ) : ℝ) ^ 2 - (∑ n, P n * ((n k : ℕ) : ℝ)) ^ 2 =
          f (ε k) * (1 - f (ε k)) ∧ f (ε k) * (1 - f (ε k)) = -β⁻¹ * deriv f (ε k)) ∧
    ((∀ x, 0 < f x ∧ f x < 1) ∧ f μ = 1 / 2 ∧ StrictAnti f ∧
      (∀ x < μ, Tendsto (fun b : ℝ => 1 / (exp (b * (x - μ)) + 1)) atTop (𝓝 1)) ∧
      (∀ x, μ < x → Tendsto (fun b : ℝ => 1 / (exp (b * (x - μ)) + 1)) atTop (𝓝 0))) := by
  intro N E Ξ P f
  let w : ℝ → K → Fin 2 → ℝ := fun m k b => exp (-β * ((b : ℕ) : ℝ) * (ε k - m))
  have hw (m : ℝ) (n : K → Fin 2) : exp (-β * (E n - m * N n)) = ∏ k, w m k (n k) := by
    rw [← exp_sum]
    congr 1
    dsimp only [N, E, w]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hw0 (m : ℝ) (k : K) : w m k 0 = 1 := by simp [w]
  have hw1 (m : ℝ) (k : K) : w m k 1 = exp (-β * (ε k - m)) := by simp [w]
  have hΞ (m : ℝ) : Ξ m = ∏ k, (1 + exp (-β * (ε k - m))) := by
    simp only [Ξ, Chemistry.FiniteEnsembles.partitionFunction, hw, ← Fintype.prod_sum,
      Fin.sum_univ_two, hw0, hw1]
  let q : K → Fin 2 → ℝ := fun k b => if b = 1 then f (ε k) else 1 - f (ε k)
  have hq (k : K) : ∑ b, q k b = 1 := by
    rw [Fin.sum_univ_two]
    simp [q]
  -- Normalize each mode's two weights separately.
  have hP (n : K → Fin 2) : P n = ∏ k, q k (n k) := by
    change exp (-β * (E n - μ * N n)) / Ξ μ = _
    rw [hw, hΞ, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hr : f (ε k) = exp (-β * (ε k - μ)) / (1 + exp (-β * (ε k - μ))) :=
      (occupation_eq_weight_ratio _).trans (by rw [neg_mul])
    have hden : 0 < 1 + exp (-β * (ε k - μ)) := by positivity
    generalize n k = b
    fin_cases b
    · change w μ k (0 : Fin 2) / _ = q k 0
      simp only [q, show (0 : Fin 2) ≠ 1 by decide, ite_false, hw0, hr]
      field_simp
      ring
    · change w μ k (1 : Fin 2) / _ = q k 1
      simp [q, hw1, hr]
  have hMarginal (k : K) : ∑ n ∈ Finset.univ.filter (fun n : K → Fin 2 => n k = 1), P n =
      f (ε k) := by
    simp only [hP, sum_prod_on_occupied_mode q hq, q, ite_true]
  have hbit (b : Fin 2) : ((b : ℕ) : ℝ) = if b = 1 then 1 else 0 := by
    fin_cases b <;> norm_num
  have hmean (k : K) : ∑ n, P n * ((n k : ℕ) : ℝ) = f (ε k) := by
    rw [← hMarginal k, Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ => by by_cases hn : n k = 1 <;> simp [hbit, hn]
  have hlog : HasDerivAt (fun m => log (Ξ m)) (∑ k, β * f (ε k)) μ := by
    have heq : (fun m => log (Ξ m)) =
        fun m => ∑ k, log (1 + exp (-β * (ε k - m))) := by
      funext m
      rw [hΞ, log_prod]
      intro k _
      positivity
    rw [heq]
    exact HasDerivAt.fun_sum fun k _ => hasDerivAt_log_mode (ε k) β μ
  refine ⟨hΞ μ, ⟨hP, hMarginal⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [N, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hmean]
  · rw [hlog.deriv, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
  · simp only [E, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, hmean, mul_comm]
  · intro k
    constructor
    · have hsquare (b : Fin 2) : ((b : ℕ) : ℝ) ^ 2 = ((b : ℕ) : ℝ) := by
        rw [hbit]
        split <;> norm_num
      simp only [hsquare, hmean]
      ring
    · rw [(hasDerivAt_occupation β μ (ε k)).deriv]
      change f (ε k) * (1 - f (ε k)) = -β⁻¹ * (-β * (f (ε k) * (1 - f (ε k))))
      rw [← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hβ.ne', one_mul]
  · intro x
    have hx := exp_pos (β * (x - μ))
    exact ⟨one_div_pos.mpr (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  · simp [f]
    norm_num
  · intro x y hxy
    exact one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy μ) hβ)) 1)
  · intro x hx
    have h : Tendsto (fun b : ℝ => exp (b * (x - μ))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hx))
    simpa only [zero_add, one_div, inv_one] using
      (h.add_const (1 : ℝ)).inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0)
  · intro x hx
    have h : Tendsto (fun b : ℝ => exp (b * (x - μ))) atTop atTop :=
      tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hx))
    have hden : Tendsto (fun b : ℝ => exp (b * (x - μ)) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 h
    simpa only [one_div, Pi.inv_def] using hden.inv_tendsto_atTop

end WantedExt.Physics
