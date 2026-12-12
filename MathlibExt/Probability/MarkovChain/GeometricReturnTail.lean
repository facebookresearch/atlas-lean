/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Probability.Process.HittingTime
public import MathlibExt.Probability.FiniteMarkovChain
import MathlibExt.Probability.MarkovChain.AbsorptionPath
import MathlibExt.Probability.FiniteMarkovChainConstruction
import MathlibExt.Probability.MarkovChainChapmanKolmogorov
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Geometric tails for positive-time returns, uniform in the initial law and target -/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal Topology
open MathlibExt.Probability.FiniteMarkovChain

namespace MathlibExt.Probability.FiniteMarkovChainGeometricReturnTail

variable {M : ℕ}
local notation "S" => Fin (M + 1)

open MathlibExt.Probability.MarkovChainConstruction in
private lemma kernel_power (P : StochasticMatrix M) (n : ℕ) (x y : S) :
    ((finiteChainKernel P ^ n) x) {y} = ENNReal.ofReal (P.matPow n x y) := by
  have hX := isFiniteMarkovChain_markovChainMeasure P x
  have h := hX.toIsMarkovChain.map_eq_bind_pow 0 n
  simp only [Nat.zero_add, markovChainMeasure_initial_distribution,
    Measure.dirac_bind (finiteChainKernel P ^ n).measurable] at h
  rw [← h, Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton y),
    ← hX.measureReal_eq_matPow (ae_eval_zero_markovChainMeasure P x) n y]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

-- From a past event on which the current state is x, the j-step success probability is P^j(x, y).
private lemma branch_mass {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {P : StochasticMatrix M} {X : ℕ → Ω → S} {ℱ : Filtration ℕ m}
    (hX : IsFiniteMarkovChain X P ℱ μ) {b : ℕ} (j : ℕ) {C : Set Ω} (hC : MeasurableSet[ℱ b] C)
    (x y : S) (hx : ∀ ω ∈ C, X b ω = x) :
    μ.real (C ∩ X (b + j) ⁻¹' {y}) = μ.real C * P.matPow j x y := by
  have hm := hX.toIsMarkovChain
  let V := ({y} : Set S).indicator (fun _ ↦ (1 : ℝ)) ∘ X (b + j)
  have he : V = (X (b + j) ⁻¹' {y}).indicator 1 := by
    funext ω; exact (Set.indicator_comp_right (X (b + j))).symm
  have hB := ((hX.adapted (b + j)).mono (ℱ.le _) le_rfl) (measurableSet_singleton y)
  have hi : Integrable V μ := he ▸ (integrable_const 1).indicator hB
  have h1 := setIntegral_condExp (ℱ.le b) hi hC
  have h2 := hm.condExp_indicator_eq b j (measurableSet_singleton y)
  have h3 : ∫ ω in C, V ω ∂μ = μ.real (C ∩ X (b + j) ⁻¹' {y}) := by
    rw [he, setIntegral_indicator hB]; simp
  rw [← h3, ← h1]; calc
    _ = ∫ _ in C, P.matPow j x y ∂μ := by
      apply setIntegral_congr_ae ((ℱ.le b) _ hC)
      filter_upwards [h2] with ω hω hw
      rw [show μ[V | ℱ b] ω = _ from hω, hx ω hw, kernel_power,
        ENNReal.toReal_ofReal (StochasticMatrix.matPow_nonneg ..)]
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

private lemma partition_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (C : Set Ω) (v : Ω → S) (hv : Measurable v) :
    μ.real C = ∑ i, μ.real (C ∩ v ⁻¹' {i}) := by
  simpa [measureReal_restrict_apply, hv (measurableSet_singleton _), inter_comm] using
    (sum_measureReal_preimage_singleton (μ := μ.restrict C) univ
      (fun i _ ↦ hv (measurableSet_singleton i))).symm

private lemma tail_step {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : StochasticMatrix M} {X : ℕ → Ω → S} {ℱ : Filtration ℕ m}
    (hX : IsFiniteMarkovChain X P ℱ μ) (y : S) {ε : ℝ} {L : ℕ}
    (hpath : ∀ x, ∃ j, 1 ≤ j ∧ j ≤ L ∧ ε ≤ P.matPow j x y) (b : ℕ) :
    let C := fun (n : ℕ) ↦ {ω | (n : WithTop ℕ) < hittingAfter X {y} 1 ω}
    μ.real (C (b + L)) ≤ (1 - ε) * μ.real (C b) := by
  intro C
  have hstop := Adapted.isStoppingTime_hittingAfter (n := 1) hX.adapted (measurableSet_singleton y)
  have hCm (n) : MeasurableSet[ℱ n] (C n) := hstop.measurableSet_gt n
  have hmeas (n) : Measurable (X n) := (hX.adapted n).mono (ℱ.le n) le_rfl
  rw [partition_mass μ _ (X b) (hmeas b),
    partition_mass μ (C b) (X b) (hmeas b), Finset.mul_sum]
  apply sum_le_sum; intro x _
  obtain ⟨j, hj, hjL, hxy⟩ := hpath x
  let D := C b ∩ X b ⁻¹' {x}
  have hD : MeasurableSet[ℱ b] D := (hCm b).inter ((hX.adapted b) (measurableSet_singleton x))
  have hb := branch_mass hX j hD x y (fun ω h ↦ h.2)
  have hsub : C (b + L) ∩ X b ⁻¹' {x} ⊆ D \ (X (b + j) ⁻¹' {y}) := by
    intro ω h
    have hlt : ((b + L : ℕ) : WithTop ℕ) < hittingAfter X {y} 1 ω := h.1
    exact ⟨⟨lt_of_le_of_lt (by exact_mod_cast Nat.le_add_right b L) hlt, h.2⟩,
      notMem_of_lt_hittingAfter
        (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.add_le_add_left hjL b)) hlt)
        (by omega : 1 ≤ b + j)⟩
  have hrem := measureReal_inter_add_sdiff (μ := μ) (s := D)
    ((hmeas (b + j)) (measurableSet_singleton y))
  apply (measureReal_mono hsub).trans
  change _ ≤ (1 - ε) * μ.real D
  nlinarith [mul_le_mul_of_nonneg_left hxy (measureReal_nonneg (μ := μ) (s := D))]

-- On block k the squared time is at most the squared upper endpoint. The weighted geometric
-- series is summable, and a separate tail limit rules out the value infinity almost surely.
private lemma finite_square_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → WithTop ℕ} {L : ℕ} (hL : 0 < L) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1)
    (hm : ∀ k : ℕ, MeasurableSet {ω | ((k * L : ℕ) : WithTop ℕ) < T ω})
    (ht : ∀ k : ℕ, μ {ω | ((k * L : ℕ) : WithTop ℕ) < T ω} ≤ ENNReal.ofReal (r ^ k)) :
    (∀ᵐ ω ∂μ, T ω < ⊤) ∧ (∫⁻ ω, ENat.toENNReal (T ω) ^ 2 ∂μ) < ⊤ := by
  let B (k : ℕ) := {ω | ((k * L : ℕ) : WithTop ℕ) < T ω}
  have ha : ∀ᵐ ω ∂μ, T ω < ⊤ := by
    rw [ae_iff]; apply le_antisymm _ (bot_le)
    have hz := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr')
    rw [ENNReal.ofReal_zero] at hz
    apply ge_of_tendsto' hz; intro k; apply (measure_mono ?_).trans (ht k)
    intro ω h; change ¬ T ω < ⊤ at h; simp only [not_lt, top_le_iff] at h
    change ((k * L : ℕ) : WithTop ℕ) < T ω; rw [h]; exact WithTop.coe_lt_top _
  let c (k : ℕ) : ℝ := (((k + 1 : ℕ) * L : ℕ) : ℝ) ^ 2
  have hc (k : ℕ) : 0 ≤ c k := sq_nonneg _
  have hsum : Summable (fun k : ℕ ↦ c k * r ^ k) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one 2
      (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr.le]))
    apply (h.mul_right ((L : ℝ) ^ 2 / r)).congr; intro n
    simp only [c, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ r]; field_simp
  let F (k : ℕ) := (B k).indicator (fun _ ↦ ENNReal.ofReal (c k))
  have hmaj : (fun ω ↦ ENat.toENNReal (T ω) ^ 2) ≤ᵐ[μ] fun ω ↦ ∑' k, F k ω := by
    filter_upwards [ha] with ω hω
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω.ne
    cases n with
    | zero => rw [← hn]; change ENat.toENNReal (0 : ℕ∞) ^ 2 ≤ _; simp
    | succ n =>
      let k := n / L
      have hb : ω ∈ B k := by
        change ((k * L : ℕ) : WithTop ℕ) < T ω; rw [← hn]; exact WithTop.coe_lt_coe.mpr
          (Nat.lt_succ_of_le (Nat.div_mul_le_self ..))
      apply LE.le.trans _ (le_tsum (fun i ↦ F i ω) k)
      rw [show F k ω = ENNReal.ofReal (c k) from indicator_of_mem hb _, ← hn]
      change ENat.toENNReal ((n + 1 : ℕ) : ℕ∞) ^ 2 ≤ _
      rw [ENat.toENNReal_coe]
      simp only [c, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      apply pow_le_pow_left₀ (bot_le) _; exact_mod_cast
        (show n + 1 ≤ (k + 1) * L by simpa [k, mul_comm] using Nat.lt_mul_div_succ n hL)
  refine ⟨ha, (lintegral_mono_ae hmaj).trans_lt ?_⟩
  rw [lintegral_tsum (fun k ↦ (measurable_const.indicator (hm k)).aemeasurable)]
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := ∑' k, c k * r ^ k))
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hc k) (pow_nonneg hr.le k)) hsum]
  apply tsum_le_tsum; intro k
  change (∫⁻ ω, F k ω ∂μ) ≤ ENNReal.ofReal (c k * r ^ k)
  rw [show (∫⁻ ω, F k ω ∂μ) = ENNReal.ofReal (c k) * μ (B k) from
    lintegral_indicator_const (hm k) _, ENNReal.ofReal_mul (hc k)]
  exact mul_le_mul_right (ht k) _

universe u

/-- **Uniform geometric hitting and return tails for a finite irreducible chain.**
For a finite nonempty irreducible chain there exist a block length $L\ge1$ and $0<\varepsilon<1$
that work for all target states $y$, starting laws and realizations of the chain. Let $H$ be the
first visit to $y$ from time zero and $R$ the first visit from time one, with infinity for a
missing visit. For every $k\ge0$, $P(H>kL)\le P(R>kL)\le(1-\varepsilon) ^ k$. Both times are
almost surely finite and have finite second moments.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer,
*Markov Chains and Mixing Times*, 2nd ed. (2017),
[§1.5.2, Lemma 1.13, (1.17)–(1.18), pp. 10–11](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=26),
for the uniform block estimate from a specified state. The arbitrary starting law and
second-moment bounds are explicit here. -/
theorem exists_uniform_geometric_return_tail
    {M : ℕ} (P : StochasticMatrix M) (hirr : P.IsIrreducible) :
    ∃ L : ℕ, ∃ ε : ℝ, 1 ≤ L ∧ 0 < ε ∧ ε < 1 ∧
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : ℕ → Ω → Fin (M + 1)) (ℱ : Filtration ℕ m) (y : Fin (M + 1)),
        FiniteMarkovChain.IsFiniteMarkovChain X P ℱ μ →
        let H := hittingAfter X {y} 0
        let R := hittingAfter X {y} 1
        (∀ k : ℕ,
          μ {ω | (k * L : WithTop ℕ) < H ω} ≤ μ {ω | (k * L : WithTop ℕ) < R ω} ∧
          μ {ω | (k * L : WithTop ℕ) < R ω} ≤ ENNReal.ofReal ((1 - ε) ^ k)) ∧
        (∀ᵐ ω ∂μ, H ω < ⊤) ∧
        (∀ᵐ ω ∂μ, R ω < ⊤) ∧
        (∫⁻ ω, (ENat.toENNReal (H ω)) ^ 2 ∂μ) < ⊤ ∧
        (∫⁻ ω, (ENat.toENNReal (R ω)) ^ 2 ∂μ) < ⊤ := by
  classical
  choose n hn hp using hirr
  let N := fun z : Fin (M + 1) × Fin (M + 1) ↦ n z.1 z.2
  let v := fun z : Fin (M + 1) × Fin (M + 1) ↦ P.matPow (N z) z.1 z.2
  let L := univ.sup N + 1
  let ε := min (univ.inf' univ_nonempty v) (1 / 2 : ℝ)
  have hL : 0 < L := Nat.succ_pos _
  have he : 0 < ε := lt_min ((lt_inf'_iff _).mpr fun z _ ↦ hp ..) (by norm_num)
  have he' : ε < 1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  have hpath (y x : Fin (M + 1)) : ∃ j, 1 ≤ j ∧ j ≤ L ∧ ε ≤ P.matPow j x y := by
    refine ⟨n x y, hn x y, ?_, (min_le_left ..).trans (inf'_le v (mem_univ (x, y)))⟩
    exact (le_sup (f := N) (mem_univ (x, y))).trans (Nat.le_succ _)
  refine ⟨L, ε, hL, he, he', ?_⟩
  intro Ω m μ _ X ℱ y hX H R
  have hHR : H ≤ R := hittingAfter_mono X {y} (by decide : (0 : ℕ) ≤ 1)
  have htail (k : ℕ) : μ.real {ω | ((k * L : ℕ) : WithTop ℕ) < R ω} ≤ (1 - ε) ^ k := by
    induction k with
    | zero => simpa only [zero_mul, pow_zero] using
        measureReal_le_one (μ := μ) (s := {ω | ((0 : ℕ) : WithTop ℕ) < R ω})
    | succ k ih =>
      rw [Nat.succ_mul, pow_succ']
      exact (tail_step hX y (hpath y) (k * L)).trans
        (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr he'.le))
  have ht (k : ℕ) : μ {ω | ((k * L : ℕ) : WithTop ℕ) < R ω} ≤ ENNReal.ofReal ((1 - ε) ^ k) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]; exact ENNReal.ofReal_le_ofReal (htail k)
  have hstop := Adapted.isStoppingTime_hittingAfter (n := 1) hX.adapted (measurableSet_singleton y)
  have hm (k : ℕ) : MeasurableSet {ω | ((k * L : ℕ) : WithTop ℕ) < R ω} :=
    ℱ.le _ _ (hstop.measurableSet_gt (k * L))
  obtain ⟨ha, hi⟩ := finite_square_of_tail hL (sub_pos.mpr he') (by linarith : 1 - ε < 1) hm ht
  refine ⟨fun k ↦ ⟨measure_mono (fun ω hw ↦ lt_of_lt_of_le hw (hHR ω)), ?_⟩,
    ha.mono (fun ω hw ↦ (hHR ω).trans_lt hw), ha, ?_, hi⟩
  · simpa only [Nat.cast_mul] using ht k
  · apply lt_of_le_of_lt _ hi
    exact lintegral_mono fun ω ↦ pow_le_pow_left₀ bot_le (ENat.toENNReal_mono (hHR ω)) 2

end MathlibExt.Probability.FiniteMarkovChainGeometricReturnTail
