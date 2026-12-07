/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.Probability.Distributions.Gaussian.Real
import CSLibExt.MachineLearning.Bandit.DivergenceDecomposition
import CSLibExt.MachineLearning.Bandit.RegretDecomposition
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.InformationTheory.BretagnolleHuber
import MathlibExt.InformationTheory.ScalarGaussianKL

/-!
# A minimax lower bound for Gaussian bandits

For `k ≥ 2` arms and a horizon `n ≥ k - 1`, every policy `π` has a mean vector `μ ∈ [0, 1]^k`
whose Gaussian bandit `ν_μ`, with reward laws `N(μ_i, 1)`, gives it regret at least
`√((k - 1) n) / 27` (`exists_sqrt_div_le_regret_gaussianReal`).

## Proof outline

The proof is that of Lattimore and Szepesvári. Let `Δ = √((k - 1) / (4 n)) ≤ 1/2` and
`μ = (Δ, 0, …, 0)`. Among the arms `j ≥ 2`, an arm `i` with the smallest expected pull count under
`ν_μ` has `𝔼_μ[T_i(n)] ≤ n / (k - 1)`; let `μ'` be `μ` with `μ'_i = 2Δ`. The divergence
decomposition and the divergence between Gaussian laws give
`D(ℙ_μ ‖ ℙ_{μ'}) = 𝔼_μ[T_i(n)] (2Δ)² / 2 ≤ 1/2`. By the regret decomposition,
`R_n(π, ν_μ) ≥ (n Δ / 2) ℙ_μ(T_1(n) ≤ n/2)` and `R_n(π, ν_{μ'}) ≥ (n Δ / 2) ℙ_{μ'}(T_1(n) > n/2)`,
and the Bretagnolle–Huber inequality bounds the sum of the two probabilities below by
`exp(-1/2) / 2`. As `n Δ = √((k - 1) n) / 2` and `exp(-1/2) ≥ 16/27`, the two regrets add up to at
least `2 √((k - 1) n) / 27`, so one of them is at least `√((k - 1) n) / 27`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (free
  online edition, <https://tor-lattimore.com/downloads/book/book.pdf>), Theorem 15.2 (p. 199) and
  its proof (pp. 200–201), which uses Lemma 15.1, Lemma 4.5 and Theorem 14.2.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/-- **Minimax regret lower bound for Gaussian bandits.** Let `k ≥ 2` and `n ≥ k - 1` be
integers. For every policy `π` (`Policy k`) there is a mean vector `μ ∈ [0, 1]^k` such that, in
the Gaussian bandit `ν_μ` whose arm `i` has law `N(μ_i, 1)` (`gaussianReal (μ i) 1`), the regret
satisfies `R_n(π, ν_μ) ≥ (1/27) √((k - 1) n)`.

In Lean, the arm `i` is stored as `i - 1`, and the Gaussian bandit `ν_μ` is every stochastic
bandit `ν` whose reward laws are `ν.law i = gaussianReal (μ i) 1`; there is exactly one. The
instance `NeZero k`, which the regret needs, follows from `k ≥ 2`.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020
(author copy), Section 15.2: Theorem 15.2 (p. 199) and its proof (pp. 200–201).
<https://tor-lattimore.com/downloads/book/book.pdf> -/
theorem exists_sqrt_div_le_regret_gaussianReal [NeZero k] (hk : 2 ≤ k) {n : ℕ} (hn : k - 1 ≤ n)
    (π : Policy k) :
    ∃ μ : Fin k → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ ν : StochasticBandit k, (∀ i, ν.law i = gaussianReal (μ i) 1) →
        √(((k : ℝ) - 1) * n) / 27 ≤ regret ν π n := by
  classical
  -- The constants.
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hnR : (k : ℝ) - 1 ≤ n := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h
  have hn0 : (0 : ℝ) < n := by linarith
  set Δ : ℝ := √(((k : ℝ) - 1) / (4 * n)) with hΔ_def
  have hΔ0 : 0 ≤ Δ := Real.sqrt_nonneg _
  have hΔsq : Δ ^ 2 = ((k : ℝ) - 1) / (4 * n) := Real.sq_sqrt (by positivity)
  have hΔhalf : Δ ≤ 1 / 2 := by
    have h : ((k : ℝ) - 1) / (4 * n) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    nlinarith
  have hnΔ : n * Δ = √(((k : ℝ) - 1) * n) / 2 := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n * Δ), mul_pow, hΔsq, ← h4,
      ← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    field_simp
  have hexp : (16 : ℝ) / 27 ≤ Real.exp (-(1 / 2)) := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have h2 : Real.exp (1 / 2) < 27 / 16 := by
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  -- The Gaussian bandits.
  have hbandit : ∀ (m : Fin k → ℝ) (ν : StochasticBandit k),
      (∀ i, ν.law i = gaussianReal (m i) 1) →
        ν = ⟨fun j ↦ gaussianReal (m j) 1, fun _ ↦ inferInstance⟩ := by
    intro m ν h
    cases ν with
    | mk law _ =>
      simp only [StochasticBandit.mk.injEq]
      funext j
      exact h j
  have hfin : ∀ m : Fin k → ℝ,
      (⟨fun j ↦ gaussianReal (m j) 1, fun _ ↦ inferInstance⟩ : StochasticBandit k).HasFiniteMeans :=
    fun m j ↦ memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hmean : ∀ (m : Fin k → ℝ) (j : Fin k),
      (⟨fun j ↦ gaussianReal (m j) 1, fun _ ↦ inferInstance⟩ : StochasticBandit k).mean j = m j :=
    fun m j ↦ integral_id_gaussianReal
  have hint : ∀ (Q : Measure (History k n)) [IsFiniteMeasure Q] (j : Fin k),
      Integrable (fun h ↦ (pullCount j h : ℝ)) Q := fun Q _ j ↦
    (integrable_const (n : ℝ)).mono'
      ((measurable_of_countable Nat.cast).comp (measurable_pullCount j)).aestronglyMeasurable
      (ae_of_all _ fun h ↦ by simpa using pullCount_le j h)
  have hsumT : ∀ (Q : Measure (History k n)) [IsProbabilityMeasure Q],
      ∑ j, ∫ h, (pullCount j h : ℝ) ∂Q = n := fun Q _ ↦ by
    rw [← integral_finsetSum _ fun j _ ↦ hint Q j]
    simp_rw [← Nat.cast_sum, sum_pullCount]
    simp
  -- The first environment `μ = (Δ, 0, …, 0)`, and the arm `i ≥ 2` it pulls least in expectation.
  set μ : Fin k → ℝ := fun j ↦ if j = 0 then Δ else 0 with hμ_def
  have hμ0 : μ 0 = Δ := by simp [hμ_def]
  have hμne : ∀ j, j ≠ 0 → μ j = 0 := fun j hj ↦ by simp [hμ_def, hj]
  have hμle : ∀ j, 0 ≤ μ j ∧ μ j ≤ Δ := fun j ↦ by
    by_cases hj : j = 0
    · rw [hj, hμ0]
      exact ⟨hΔ0, le_rfl⟩
    · rw [hμne j hj]
      exact ⟨le_rfl, hΔ0⟩
  set ν₀ : StochasticBandit k := ⟨fun j ↦ gaussianReal (μ j) 1, fun _ ↦ inferInstance⟩
  set P := canonicalLaw ν₀ π n
  have hone : (⟨1, by omega⟩ : Fin k) ∈ univ.erase 0 := by
    simp [Fin.ext_iff]
  obtain ⟨i, hi_mem, hi_min⟩ :=
    (univ.erase (0 : Fin k)).exists_min_image (fun j ↦ ∫ h, (pullCount j h : ℝ) ∂P) ⟨_, hone⟩
  have hi0 : i ≠ 0 := ne_of_mem_erase hi_mem
  have hTi : ((k : ℝ) - 1) * ∫ h, (pullCount i h : ℝ) ∂P ≤ n := by
    have hcard : ((univ.erase (0 : Fin k)).card : ℝ) = (k : ℝ) - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub (by omega),
        Nat.cast_one]
    calc ((k : ℝ) - 1) * ∫ h, (pullCount i h : ℝ) ∂P
        = ∑ _j ∈ univ.erase (0 : Fin k), ∫ h, (pullCount i h : ℝ) ∂P := by
          rw [sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ j ∈ univ.erase (0 : Fin k), ∫ h, (pullCount j h : ℝ) ∂P :=
          sum_le_sum fun j hj ↦ hi_min j hj
      _ ≤ ∑ j, ∫ h, (pullCount j h : ℝ) ∂P :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦
            integral_nonneg fun h ↦ Nat.cast_nonneg _
      _ = n := hsumT P
  -- The second environment: `μ` with `μ'_i = 2Δ`.
  set μ' : Fin k → ℝ := fun j ↦ if j = i then 2 * Δ else μ j with hμ'_def
  have hμ'i : μ' i = 2 * Δ := by simp [hμ'_def]
  have hμ'ne : ∀ j, j ≠ i → μ' j = μ j := fun j hj ↦ by simp [hμ'_def, hj]
  have hμ'le : ∀ j, 0 ≤ μ' j ∧ μ' j ≤ 2 * Δ := fun j ↦ by
    by_cases hj : j = i
    · rw [hj, hμ'i]
      exact ⟨by linarith, le_rfl⟩
    · rw [hμ'ne j hj]
      exact ⟨(hμle j).1, by linarith [(hμle j).2]⟩
  set ν₁ : StochasticBandit k := ⟨fun j ↦ gaussianReal (μ' j) 1, fun _ ↦ inferInstance⟩
  set P' := canonicalLaw ν₁ π n
  -- The divergence decomposition: `D(ℙ_μ ‖ ℙ_{μ'}) = 𝔼_μ[T_i(n)] (2Δ)² / 2 ≤ 1/2`.
  have hKL : klDiv P P' ≤ ENNReal.ofReal (1 / 2) := by
    obtain ⟨hdec, hcount⟩ := klDiv_canonicalLaw_eq_sum ν₀ ν₁ π n
    rw [hdec, sum_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ absurd (mem_univ i) h)]
    · have hkl : klDiv (ν₀.law i) (ν₁.law i) = ENNReal.ofReal (2 * Δ ^ 2) := by
        change klDiv (gaussianReal (μ i) 1) (gaussianReal (μ' i) 1) = _
        rw [MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal _ _ _ _ one_pos
            one_pos, NNReal.coe_one,
          MathlibExt.InformationTheory.ScalarGaussianKL.scalarGaussianKLReal_same_variance
            _ _ _ one_ne_zero, hμ'i, hμne i hi0]
        congr 1
        ring
      have hE : ∫⁻ h, (pullCount i h : ℝ≥0∞) ∂P = ENNReal.ofReal (∫ h, (pullCount i h : ℝ) ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint P i) (ae_of_all _ fun h ↦ Nat.cast_nonneg _)]
        simp
      rw [hcount i, hE, hkl, ← ENNReal.ofReal_mul (integral_nonneg fun h ↦ Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk0 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      calc (∫ h, (pullCount i h : ℝ) ∂P) * (2 * Δ ^ 2)
          ≤ (n / ((k : ℝ) - 1)) * (2 * Δ ^ 2) := by
            gcongr
            rw [le_div_iff₀ hk0, mul_comm]
            exact hTi
        _ = 1 / 2 := by
            rw [hΔsq]
            field_simp
            ring
    · have hlaw : ν₀.law j = ν₁.law j := by
        change gaussianReal (μ j) 1 = gaussianReal (μ' j) 1
        rw [hμ'ne j hj]
      rw [hlaw, klDiv_self, mul_zero]
  -- The Bretagnolle–Huber inequality on the event `{T_1(n) ≤ n/2}`.
  set A : Set (History k n) := {h | 2 * pullCount 0 h ≤ n} with hA_def
  have hA : MeasurableSet A := measurable_pullCount 0 (MeasurableSet.of_discrete
    (s := {m : ℕ | 2 * m ≤ n}))
  have hBH : 2⁻¹ * Real.exp (-(1 / 2)) ≤ P.real A + P'.real Aᶜ := by
    have h := inv_two_mul_exp_neg_klDiv_le_measure_add_measure_compl P P' hA
    have hD_ne : klDiv P P' ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
    have hDreal : (klDiv P P').toReal ≤ 1 / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num) hKL
    rw [← EReal.coe_ennreal_toReal hD_ne, ← EReal.coe_neg, EReal.exp_coe] at h
    have h1 : ENNReal.ofReal (2⁻¹ * Real.exp (-(1 / 2))) ≤ P A + P' Aᶜ := by
      calc ENNReal.ofReal (2⁻¹ * Real.exp (-(1 / 2)))
          = 2⁻¹ * ENNReal.ofReal (Real.exp (-(1 / 2))) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
              ENNReal.ofReal_ofNat]
        _ ≤ 2⁻¹ * ENNReal.ofReal (Real.exp (-(klDiv P P').toReal)) := by
            gcongr
        _ ≤ P A + P' Aᶜ := h
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      measure_ne_top _ _⟩) h1
    rwa [ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  -- The regret decomposition: a lower bound for each environment.
  have hreg : ∀ (m : Fin k → ℝ) (B : Set (History k n)), MeasurableSet B → ∀ c : ℝ,
      (∀ h, B.indicator (fun _ ↦ c) h ≤
        ∑ j, ((⟨fun j ↦ gaussianReal (m j) 1, fun _ ↦ inferInstance⟩ :
          StochasticBandit k).maxMean - m j) * (pullCount j h : ℝ)) →
      c * (canonicalLaw ⟨fun j ↦ gaussianReal (m j) 1, fun _ ↦ inferInstance⟩ π n).real B ≤
        regret ⟨fun j ↦ gaussianReal (m j) 1, fun _ ↦ inferInstance⟩ π n := by
    intro m B hB c hc
    set ν : StochasticBandit k := ⟨fun j ↦ gaussianReal (m j) 1, fun _ ↦ inferInstance⟩
    have hmean' : ∀ j, ν.mean j = m j := hmean m
    rw [regret_eq_sum_sub_mul_integral_pullCount ν π (hfin m) n]
    simp_rw [hmean', ← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ ↦ (hint _ j).const_mul _, mul_comm,
      ← smul_eq_mul, ← integral_indicator_const _ hB]
    exact integral_mono ((integrable_const c).indicator hB)
      (integrable_finsetSum _ fun j _ ↦ (hint _ j).const_mul _) hc
  have hmax₀ : ν₀.maxMean = Δ := by
    refine le_antisymm (sup'_le _ _ fun j _ ↦ ?_) ?_
    · rw [hmean μ j]
      exact (hμle j).2
    · have h := ν₀.mean_le_maxMean 0
      rwa [hmean μ 0, hμ0] at h
  have hmax₁ : ν₁.maxMean = 2 * Δ := by
    refine le_antisymm (sup'_le _ _ fun j _ ↦ ?_) ?_
    · rw [hmean μ' j]
      exact (hμ'le j).2
    · have h := ν₁.mean_le_maxMean i
      rwa [hmean μ' i, hμ'i] at h
  have hR₀ : n * Δ / 2 * P.real A ≤ regret ν₀ π n := by
    refine hreg μ A hA _ fun h ↦ ?_
    rw [hmax₀]
    have hsum : ∑ j, (Δ - μ j) * (pullCount j h : ℝ) = Δ * (n - pullCount 0 h) := by
      rw [sum_congr rfl fun j _ ↦ sub_mul Δ (μ j) (pullCount j h : ℝ), sum_sub_distrib,
        ← mul_sum, ← Nat.cast_sum, sum_pullCount,
        sum_eq_single (0 : Fin k) (fun j _ hj ↦ by rw [hμne j hj, zero_mul])
          (fun h ↦ absurd (mem_univ _) h), hμ0]
      ring
    rw [hsum]
    have hle : (pullCount 0 h : ℝ) ≤ n := by exact_mod_cast pullCount_le 0 h
    by_cases hh : h ∈ A
    · rw [Set.indicator_of_mem hh]
      have h2 : (2 * pullCount 0 h : ℝ) ≤ n := by exact_mod_cast hh
      nlinarith
    · rw [Set.indicator_of_notMem hh]
      exact mul_nonneg hΔ0 (by linarith)
  have hR₁ : n * Δ / 2 * P'.real Aᶜ ≤ regret ν₁ π n := by
    refine hreg μ' Aᶜ hA.compl _ fun h ↦ ?_
    rw [hmax₁]
    have hnn : ∀ j, 0 ≤ (2 * Δ - μ' j) * (pullCount j h : ℝ) := fun j ↦ by
      refine mul_nonneg ?_ (Nat.cast_nonneg _)
      linarith [(hμ'le j).2]
    have h0 : (2 * Δ - μ' 0) * (pullCount 0 h : ℝ) = Δ * pullCount 0 h := by
      rw [hμ'ne 0 hi0.symm, hμ0]
      ring
    have hsingle := single_le_sum (fun j _ ↦ hnn j) (mem_univ (0 : Fin k))
    rw [h0] at hsingle
    by_cases hh : h ∈ Aᶜ
    · rw [Set.indicator_of_mem hh]
      have h2 : (n : ℝ) < 2 * pullCount 0 h := by
        have : ¬ 2 * pullCount 0 h ≤ n := hh
        exact_mod_cast not_le.mp this
      nlinarith
    · rw [Set.indicator_of_notMem hh]
      exact (mul_nonneg hΔ0 (Nat.cast_nonneg _)).trans hsingle
  -- The two regrets add up to at least `2 √((k - 1) n) / 27`.
  have htotal : 2 * (√(((k : ℝ) - 1) * n) / 27) ≤ regret ν₀ π n + regret ν₁ π n := by
    have hS : 0 ≤ √(((k : ℝ) - 1) * n) := Real.sqrt_nonneg _
    calc 2 * (√(((k : ℝ) - 1) * n) / 27)
        ≤ √(((k : ℝ) - 1) * n) / 4 * (2⁻¹ * Real.exp (-(1 / 2))) := by nlinarith
      _ = n * Δ / 2 * (2⁻¹ * Real.exp (-(1 / 2))) := by rw [hnΔ]; ring
      _ ≤ n * Δ / 2 * (P.real A + P'.real Aᶜ) := by gcongr
      _ = n * Δ / 2 * P.real A + n * Δ / 2 * P'.real Aᶜ := by ring
      _ ≤ regret ν₀ π n + regret ν₁ π n := add_le_add hR₀ hR₁
  by_cases h₀ : √(((k : ℝ) - 1) * n) / 27 ≤ regret ν₀ π n
  · refine ⟨μ, fun j ↦ ?_, fun ν hν ↦ ?_⟩
    · exact ⟨(hμle j).1, (hμle j).2.trans (by linarith)⟩
    · rw [hbandit μ ν hν]
      exact h₀
  · refine ⟨μ', fun j ↦ ?_, fun ν hν ↦ ?_⟩
    · exact ⟨(hμ'le j).1, (hμ'le j).2.trans (by linarith)⟩
    · rw [hbandit μ' ν hν]
      linarith

end Cslib.MachineLearning.Bandit
