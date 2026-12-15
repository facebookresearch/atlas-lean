/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR

/-!
# Subcriticality of the SIR epidemic on a configuration model: the analytic step

Janson, Luczak and Windridge (2014), Section 4.1, Eqs. (4.1)–(4.3): under the degree conditions
(D1)–(D6) with `μ_I = 0`, if `R₀ ≤ 1` then `h_I(θ) < 0` for every `θ ∈ (0, 1)`.

## References

* S. Janson, M. Luczak and P. Windridge, *Law of large numbers for the SIR epidemic on a random
  graph with given degrees*, arXiv:1308.5493v3, Section 4.1, p. 17.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset Filter Topology
open scoped NNReal ENNReal

variable {d : (n : ℕ) → Fin n → ℕ} {x₀ : (n : ℕ) → Fin n → Fin 3} {p : ℕ → ℝ}
  {αS αI αR lam μ μS μI μR ρ β : ℝ}

/-- The total degree is the sum of the degree sums of the three states. -/
private theorem sum_eq_degreeSum {n : ℕ} (d : Fin n → ℕ) (x : Fin n → Fin 3) :
    ∑ i, d i = degreeSum d x 0 + degreeSum d x 1 + degreeSum d x 2 := by
  rw [← Finset.sum_fiberwise univ x d, Fin.sum_univ_three]
  rfl

/-- (D4) forces `μ = μ_S + μ_I + μ_R`. -/
private theorem Conditions.mu_eq (h : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) :
    μ = μS + μI + μR := by
  have hlim : Tendsto (fun n : ℕ => (∑ i, d n i : ℝ) / n) atTop (𝓝 (μS + μI + μR)) := by
    refine ((h.d4S.add h.d4I).add h.d4R).congr fun n => ?_
    have hs := sum_eq_degreeSum (d n) (x₀ n)
    rw [← add_div, ← add_div]
    congr 1
    exact_mod_cast hs.symm
  exact tendsto_nhds_unique h.d4 hlim

/-- (D1) and (D3) force `μ_S = α_S λ`. -/
private theorem Conditions.muS_eq (h : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) :
    μS = αS * lam := by
  have hev : ∀ᶠ n : ℕ in atTop, (count 0 (x₀ n) : ℝ) ≠ 0 := by
    filter_upwards [h.d1S.eventually (lt_mem_nhds h.αS_pos)] with n hn h0
    rw [h0, zero_div] at hn
    exact lt_irrefl _ hn
  have hlim : Tendsto (fun n : ℕ => (degreeSum (d n) (x₀ n) 0 : ℝ) / n) atTop
      (𝓝 (lam * αS)) := by
    refine (h.d3.mul h.d1S).congr' ?_
    filter_upwards [hev] with n hn
    rw [div_mul_div_comm, mul_comm (degreeSum (d n) (x₀ n) 0 : ℝ), mul_div_mul_left _ _ hn]
  rw [tendsto_nhds_unique h.d4S hlim, mul_comm]

/-- `μ_R ≥ 0`, as a limit of nonnegative numbers. -/
private theorem Conditions.muR_nonneg (h : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) : 0 ≤ μR :=
  ge_of_tendsto' h.d4R fun n => by positivity

/-- `θ - θ^(k+1) ≤ k θ (1 - θ)` on `[0, 1]`. -/
private theorem sub_pow_succ_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (k : ℕ) :
    θ - θ ^ (k + 1) ≤ k * θ * (1 - θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : θ ^ (k + 1) ≤ θ := pow_le_of_le_one h0 h1 (Nat.succ_ne_zero k)
    have : θ - θ ^ (k + 1 + 1) = (θ - θ ^ (k + 1)) + θ ^ (k + 1) * (1 - θ) := by ring
    rw [this]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h1)]

/-- `θ - θ^(k+3) < (k + 2) θ (1 - θ)` on `(0, 1)`. -/
private theorem sub_pow_add_three_lt {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (k : ℕ) :
    θ - θ ^ (k + 3) < (k + 2) * θ * (1 - θ) := by
  have hle := sub_pow_succ_le h0.le h1.le (k + 1)
  have hlt : θ ^ (k + 2) < θ := pow_lt_self_of_lt_one₀ h0 h1 (by omega)
  have : θ - θ ^ (k + 3) = (θ - θ ^ (k + 1 + 1)) + θ ^ (k + 2) * (1 - θ) := by ring
  rw [this]
  push_cast at hle ⊢
  nlinarith [mul_lt_mul_of_pos_right hlt (sub_pos.mpr h1)]

/-- The terms `(k - 1) k p_k` of `R₀` are nonnegative for a degree law `p ≥ 0`. -/
private theorem sub_one_mul_mul_nonneg (hp : ∀ k, 0 ≤ p k) (k : ℕ) :
    0 ≤ ((k : ℝ) - 1) * k * p k := by
  rcases k with _ | k
  · simp
  · rw [Nat.cast_succ, add_sub_cancel_right]
    have := hp (k + 1)
    positivity

/-- If `R₀ ≤ 1` (with a positive prefactor), the second factorial moment `∑ (k - 1) k p_k` is
finite and `β α_S ∑ (k - 1) k p_k ≤ μ (ρ + β)`. -/
private theorem summable_and_le_of_R0_le_one (hp : ∀ k, 0 ≤ p k) (hαS : 0 < αS) (hμ : 0 < μ)
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hR0 : R0 αS μ β ρ p ≤ 1) :
    Summable (fun k : ℕ => ((k : ℝ) - 1) * k * p k) ∧
      β * αS * ∑' k : ℕ, ((k : ℝ) - 1) * k * p k ≤ μ * (ρ + β) := by
  set c : ℝ := β / (ρ + β) * (αS / μ) with hc
  have hcpos : 0 < c := by positivity
  set T : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) - 1) * k * p k) with hT
  have hR0' : ENNReal.ofReal c * T ≤ 1 := hR0
  have hTne : T ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top (by simpa using hcpos)] at hR0'
    exact absurd hR0' (by simp)
  have hnn := sub_one_mul_mul_nonneg hp
  have hsum : Summable (fun k : ℕ => ((k : ℝ) - 1) * k * p k) := by
    have := ENNReal.summable_toReal hTne
    simpa [ENNReal.toReal_ofReal (hnn _)] using this
  refine ⟨hsum, ?_⟩
  have hTreal : T.toReal = ∑' k : ℕ, ((k : ℝ) - 1) * k * p k := by
    rw [hT, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp [ENNReal.toReal_ofReal (hnn _)]
  have hle : c * T.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hR0'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcpos.le, ENNReal.toReal_one] at this
  rw [hTreal, hc] at hle
  have hρβ : 0 < ρ + β := by linarith
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_one (by positivity)] at hle
  linarith

/-- **The infective drift is negative below threshold.** Let degree sequences $d_n$ and initial
states satisfy the degree conditions (D1)–(D6) (`Conditions`) with limit law $(p_k)$, limits
$\alpha_S, \alpha_I, \alpha_R$ of the fractions of susceptible, infective and recovered vertices,
mean susceptible degree $\lambda$, limits $\mu, \mu_S, \mu_R$ of the total degrees divided by $n$,
and $\mu_I = 0$; let $\beta > 0$ and $\rho \ge 0$. Let
$h_I(\theta) = \mu \theta^2 - \alpha_S \sum_k k p_k \theta^k - \mu_R \theta
- (\mu \rho / \beta) \theta (1 - \theta)$ (`hI`) and
$R_0 = \frac{\beta}{\rho + \beta} \frac{\alpha_S}{\mu} \sum_k (k - 1) k p_k \in [0, \infty]$ (`R0`).
If $R_0 \le 1$, then $h_I(\theta) < 0$ for every $\theta \in (0, 1)$.

Source: S. Janson, M. Luczak and P. Windridge, *Law of large numbers for the SIR epidemic on a
random graph with given degrees*, arXiv:1308.5493v3, Section 4.1, Eqs. (4.1)–(4.3), p. 17. The
proof here is different: it compares the terms of $h_I(\theta) / \theta$ with those of $R_0$
instead of differentiating. -/
theorem hI_neg_of_R0_le_one (h : Conditions d x₀ p αS αI αR lam μ μS 0 μR ρ) (hβ : 0 < β)
    (hρ : 0 ≤ ρ) (hR0 : R0 αS μ β ρ p ≤ 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    hI αS μ μR β ρ p θ < 0 := by
  obtain ⟨hS2, hS2le⟩ := summable_and_le_of_R0_le_one h.p_nonneg h.αS_pos h.μ_pos hβ hρ hR0
  set S2 := ∑' k : ℕ, ((k : ℝ) - 1) * k * p k with hS2def
  have hmu : μ = αS * lam + μR := by rw [h.mu_eq, h.muS_eq, add_zero]
  have hmean : Summable fun k : ℕ => (k : ℝ) * p k := h.hasSum_mean.summable
  have hθle : θ ≤ 1 := hθ1.le
  -- the series of `h_S(θ)` converges
  have hA : Summable fun k : ℕ => (k : ℝ) * p k * θ ^ k := by
    refine hmean.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    · have := h.p_nonneg k; positivity
    · have hk : 0 ≤ (k : ℝ) * p k := by have := h.p_nonneg k; positivity
      calc (k : ℝ) * p k * θ ^ k ≤ (k : ℝ) * p k * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hθ0.le hθle) hk
        _ = (k : ℝ) * p k := mul_one _
  -- the terms `t_k = k p_k (θ - θ^k)`
  set t : ℕ → ℝ := fun k => (k : ℝ) * p k * (θ - θ ^ k) with ht
  have ht_eq : t = fun k : ℕ => (k : ℝ) * p k * θ - (k : ℝ) * p k * θ ^ k := by
    funext k; simp only [ht]; ring
  have htsum : Summable t := by rw [ht_eq]; exact (hmean.mul_right θ).sub hA
  have hTsum : ∑' k, t k = lam * θ - ∑' k : ℕ, (k : ℝ) * p k * θ ^ k := by
    rw [ht_eq, (hmean.mul_right θ).tsum_sub hA, tsum_mul_right, h.hasSum_mean.tsum_eq]
  -- the term bound `t_k ≤ (k - 1) k p_k θ (1 - θ)`
  have hθθ : 0 < θ * (1 - θ) := mul_pos hθ0 (sub_pos.mpr hθ1)
  have hterm : ∀ k, t k ≤ ((k : ℝ) - 1) * k * p k * (θ * (1 - θ)) := by
    intro k
    rcases k with _ | k
    · simp [ht]
    · have hb := sub_pow_succ_le hθ0.le hθle k
      have hpk := h.p_nonneg (k + 1)
      have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * p (k + 1) := by positivity
      simp only [ht]
      calc ((k + 1 : ℕ) : ℝ) * p (k + 1) * (θ - θ ^ (k + 1))
          ≤ ((k + 1 : ℕ) : ℝ) * p (k + 1) * (k * θ * (1 - θ)) :=
            mul_le_mul_of_nonneg_left hb hk1
        _ = (((k + 1 : ℕ) : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) * p (k + 1) * (θ * (1 - θ)) := by
            push_cast; ring
  have hS2θ : Summable fun k : ℕ => ((k : ℝ) - 1) * k * p k * (θ * (1 - θ)) :=
    hS2.mul_right _
  -- rewrite `h_I(θ)` through `∑ t_k`
  have hhI : hI αS μ μR β ρ p θ =
      αS * ∑' k, t k - (μ + μ * ρ / β) * (θ * (1 - θ)) := by
    unfold hI hS
    rw [hTsum, hmu]
    ring
  rw [hhI]
  have hαS := h.αS_pos
  -- two cases: some degree `k ≥ 3` has positive mass, or none does
  by_cases hbig : ∃ k, 0 < p (k + 3)
  · obtain ⟨k, hk⟩ := hbig
    have hlt : t (k + 3) < ((((k + 3 : ℕ) : ℝ) - 1) * ((k + 3 : ℕ) : ℝ) * p (k + 3)) *
        (θ * (1 - θ)) := by
      have hb := sub_pow_add_three_lt hθ0 hθ1 k
      have hk3 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) * p (k + 3) := by positivity
      simp only [ht]
      calc ((k + 3 : ℕ) : ℝ) * p (k + 3) * (θ - θ ^ (k + 3))
          < ((k + 3 : ℕ) : ℝ) * p (k + 3) * ((k + 2) * θ * (1 - θ)) :=
            mul_lt_mul_of_pos_left hb hk3
        _ = _ := by push_cast; ring
    have hTlt : ∑' k, t k < S2 * (θ * (1 - θ)) := by
      rw [hS2def, ← tsum_mul_right]
      exact htsum.tsum_lt_tsum hterm hlt hS2θ
    have : αS * S2 ≤ μ + μ * ρ / β := by
      rw [← sub_nonneg]
      have hrw : μ + μ * ρ / β - αS * S2 = (μ * (ρ + β) - β * αS * S2) / β := by
        field_simp
        ring
      rw [hrw]
      exact div_nonneg (by linarith) hβ.le
    nlinarith [mul_lt_mul_of_pos_left hTlt hαS]
  · push Not at hbig
    have hzero : ∀ k, 3 ≤ k → p k = 0 := fun k hk => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact le_antisymm (by simpa [add_comm] using hbig m) (h.p_nonneg _)
    have hS2val : S2 = 2 * p 2 := by
      rw [hS2def, tsum_eq_sum (s := range 3) (fun k hk => by
        simp only [mem_range, not_lt] at hk; simp [hzero k hk])]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      push_cast
      ring
    have hlam : lam = p 1 + 2 * p 2 := by
      rw [← h.hasSum_mean.tsum_eq, tsum_eq_sum (s := range 3) (fun k hk => by
        simp only [mem_range, not_lt] at hk; simp [hzero k hk])]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      push_cast
      ring
    have hTle : ∑' k, t k ≤ S2 * (θ * (1 - θ)) := by
      rw [hS2def, ← tsum_mul_right]
      exact htsum.tsum_le_tsum hterm hS2θ
    have hstrict : αS * S2 < μ + μ * ρ / β := by
      have hp1 := h.p_nonneg 1
      have hμR := h.muR_nonneg
      have hdiv : 0 ≤ μ * ρ / β := by have := h.μ_pos; positivity
      have hmu2 : μ = αS * p 1 + αS * (2 * p 2) + μR := by rw [hmu, hlam]; ring
      have hap1 : 0 ≤ αS * p 1 := mul_nonneg hαS.le hp1
      have hμpos := h.μ_pos
      rw [hS2val]
      rcases h.d6 with h6 | h6 | h6
      · have := mul_pos hαS h6
        linarith
      · have : 0 < μ * ρ / β := by positivity
        linarith
      · linarith
    nlinarith [mul_le_mul_of_nonneg_left hTle hαS.le]

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
