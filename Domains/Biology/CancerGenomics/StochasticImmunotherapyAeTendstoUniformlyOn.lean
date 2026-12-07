/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StochasticImmunotherapy
public import Mathlib.Topology.UniformSpace.UniformConvergence
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Probability.StrongLaw

/-!
# Almost-sure large-population limit of the immunotherapy model

The shared unit-rate Poisson clocks satisfy the strong law at integer times. Monotonicity
extends it to uniform clock bounds on each bounded scaled interval. Combining these bounds
with almost-sure initial convergence and the localized reaction-network pathwise estimate
proves uniform convergence to a given deterministic solution on each fixed positive horizon.
The finite event clocks need not be mutually independent, and no sign restriction on the
birth-reducing competition coefficients or global existence assumption is added.

Source: M. Baar, L. Coquille, H. Mayer, M. Hölzel, M. Rogava, T. Tüting and A. Bovier,
*A stochastic model for immunotherapy of cancer*, Scientific Reports 6 (2016), 24169,
Section 2.3, Proposition 1 (numbering of the preprint arXiv:1505.00452v3); the source derives it
from S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
(1986), ch. 11, Theorem 2.1.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.StochasticImmunotherapyAeTendstoUniformlyOn

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open Domains.Biology.CancerGenomics.StochasticImmunotherapy
open MathlibExt.Biology.Dynamics

private theorem poisson_integer_limit {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {Y : ℝ≥0 → Ω → ℕ}
    (hY : IsPoissonProcess Y 1 Pr) :
    ∀ᵐ ω ∂Pr, Tendsto (fun n : ℕ => (Y n ω : ℝ) / n) atTop (𝓝 1) := by
  let D : ℕ → Ω → ℕ := fun n ω => Y (n + 1) ω - Y n ω
  have hD : ∀ n, HasLaw (D n) (poissonMeasure 1) Pr := by
    intro n
    simpa [D, Nat.cast_add, Nat.cast_one] using
      hY.hasLaw_sub (s := (n : ℝ≥0)) (t := (n + 1 : ℝ≥0)) (le_add_of_nonneg_right zero_le_one)
  have hint : Integrable (fun ω => (D 0 ω : ℝ)) Pr :=
    (hD 0).integrable_fun_comp (integrable_natCast_poissonMeasure 1)
  have hmean : (∫ ω, (D 0 ω : ℝ) ∂Pr) = 1 := by
    simpa using (hD 0).integral_comp (f := fun n : ℕ => (n : ℝ)) (by fun_prop) |>.trans
      (integral_natCast_poissonMeasure 1)
  have hind : iIndepFun D Pr := by
    simpa [D, Nat.cast_add, Nat.cast_one] using
      hY.hasIndepIncrements.nat (t := fun n : ℕ => (n : ℝ≥0))
        (fun i j hij => Nat.cast_le.mpr hij)
  have hlim := strong_law_ae_real (fun n ω => (D n ω : ℝ)) hint
    (fun i j hij => (hind.indepFun hij).comp (by fun_prop) (by fun_prop))
    (fun n => ((hD n).identDistrib (hD 0)).comp (by fun_prop))
  rw [hmean] at hlim
  filter_upwards [hlim, hY.ae_zero, hY.ae_monotone] with ω hω hz hm
  have hsum : ∀ n : ℕ, (∑ i ∈ Finset.range n, (D i ω : ℝ)) = Y n ω := by
    intro n
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [D]
      rw [Nat.cast_sub (hm (by exact_mod_cast Nat.le_succ n))]
      push_cast
      ring
  simpa only [hsum] using hω

private theorem clock_linear_bound (y : ℝ≥0 → ℕ) (hm : Monotone y)
    (hlim : Tendsto (fun n : ℕ => (y n : ℝ) / n) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, |(y t : ℝ) - t| ≤ ε * t + C := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually
    (Metric.ball_mem_nhds (1 : ℝ) hε))
  let C : ℝ := (y M : ℝ) + M
  have hC : 0 ≤ C := by positivity
  have hnat : ∀ n : ℕ, |(y n : ℝ) - n| ≤ ε * n + C := by
    intro n
    by_cases hn : M ≤ n
    · by_cases hn0 : n = 0
      · subst n
        have hy : (y 0 : ℝ) ≤ y M := by exact_mod_cast hm (by positivity : (0 : ℝ≥0) ≤ M)
        simp only [Nat.cast_zero, sub_zero, mul_zero, zero_add]
        rw [abs_of_nonneg (Nat.cast_nonneg (y 0))]
        dsimp [C]
        linarith
      · have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have h := hM n hn
        rw [Real.dist_eq, ← div_self (ne_of_gt hnr), ← sub_div, abs_div,
          abs_of_pos hnr, div_lt_iff₀ hnr] at h
        exact h.le.trans (le_add_of_nonneg_right hC)
    · have hnM : n ≤ M := le_of_not_ge hn
      have hy : (y n : ℝ) ≤ y M := by exact_mod_cast hm (Nat.cast_le.mpr hnM)
      have hnM' : (n : ℝ) ≤ M := Nat.cast_le.mpr hnM
      rw [abs_le]
      dsimp [C]
      constructor <;> nlinarith [Nat.cast_nonneg (y n) (α := ℝ), Nat.cast_nonneg n (α := ℝ)]
  refine ⟨ε + C + 1, by positivity, fun t => ?_⟩
  let n : ℕ := ⌊t⌋₊
  have hnt : (n : ℝ≥0) ≤ t := Nat.floor_le t.2
  have htn : t < (n : ℝ≥0) + 1 := Nat.lt_floor_add_one t
  have hnt' : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast hnt
  have htn' : (t : ℝ) < (n : ℝ) + 1 := by exact_mod_cast htn
  have hlo : (y n : ℝ) ≤ y t := by exact_mod_cast hm hnt
  have hhi : (y t : ℝ) ≤ y (n + 1 : ℕ) := by
    exact_mod_cast hm (by simpa using htn.le)
  have hn := hnat n
  have hn1 := hnat (n + 1)
  rw [abs_le] at hn hn1 ⊢
  simp only [Nat.cast_add, Nat.cast_one] at hn1 hhi
  constructor <;> nlinarith

private theorem clock_uniform_bound (y : ℝ≥0 → ℕ) (hm : Monotone y)
    (hlim : Tendsto (fun n : ℕ => (y n : ℝ) / n) atTop (𝓝 1))
    {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∀ᶠ K : ℕ in atTop, ∀ a ∈ Icc 0 A,
      |(y (Real.toNNReal (K * a)) : ℝ) / K - a| ≤ η := by
  let ε : ℝ := η / (2 * (A + 1))
  have hε : 0 < ε := div_pos hη (by linarith)
  obtain ⟨C, hC, hb⟩ := clock_linear_bound y hm hlim hε
  have hzero := tendsto_const_div_atTop_nhds_zero_nat C
  filter_upwards [eventually_gt_atTop (0 : ℕ), hzero.eventually
    (gt_mem_nhds (half_pos hη))] with K hK hCK
  intro a ha
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKa : 0 ≤ (K : ℝ) * a := mul_nonneg hKr.le ha.1
  have hb' := hb (Real.toNNReal (K * a))
  rw [Real.coe_toNNReal _ hKa] at hb'
  have heq : (y (Real.toNNReal (K * a)) : ℝ) / K - a =
      ((y (Real.toNNReal (K * a)) : ℝ) - K * a) / K := by
    field_simp
  rw [heq, abs_div, abs_of_pos hKr, div_le_iff₀ hKr]
  have hεA : ε * A ≤ η / 2 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hCa : C < η / 2 * K := (div_lt_iff₀ hKr).mp hCK
  have hεa : ε * a ≤ η / 2 := (mul_le_mul_of_nonneg_left ha.2 hε.le).trans hεA
  nlinarith


open StochasticCRNLLN

/-- **Almost-sure large-population limit of the immunotherapy model.** Let `M` be the parameters
of the model on finite genotype, phenotype, T-cell and cytokine types and `Pr` a probability
measure. For every event `r` let `Y r` be a Poisson process of rate `1` under `Pr`, the same for
every scale `K`, and for every scale `K` let almost every sample path `X K ω` of the counts solve
the random time-change equations of the model at scale `K` driven by the paths of the `Y r`
(`StochasticCRNLLN.IsChainPath (M.chain K)`). Suppose that almost surely the rescaled initial
counts `X K ω 0 / K` converge to `v₀` as `K → ∞`, and let `x` be a solution of the system of
Proposition 1 (`Params.IsSolution`) with `x 0 = v₀`. Then for every `T > 0`, almost surely the
rescaled counts `X K ω t / K` converge to `x t` uniformly in `t ∈ [0, T]` as `K → ∞`.

Source: M. Baar, L. Coquille, H. Mayer, M. Hölzel, M. Rogava, T. Tüting and A. Bovier,
*A stochastic model for immunotherapy of cancer*, Scientific Reports 6 (2016), 24169,
Section 2.3, Proposition 1 (numbering of the preprint arXiv:1505.00452v3); the source derives it
from S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
(1986), ch. 11, Theorem 2.1. -/
public theorem ae_tendstoUniformlyOn {G P Z W : Type*} [Fintype G] [Fintype P]
    [Fintype Z] [Fintype W] [DecidableEq G] [DecidableEq P] [DecidableEq Z] [DecidableEq W]
    (M : Params G P Z W) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {Y : Event G P Z W → ℝ≥0 → Ω → ℕ}
    {X : ℕ → Ω → ℝ → Trait G P Z W → ℕ} {v₀ : Trait G P Z W → ℝ} {x : ℝ → Trait G P Z W → ℝ}
    (hY : ∀ r, IsPoissonProcess (Y r) 1 Pr)
    (hchain : ∀ K, ∀ᵐ ω ∂Pr,
      StochasticCRNLLN.IsChainPath (M.chain K) (fun r u => Y r u ω) (X K ω))
    (hinit : ∀ᵐ ω ∂Pr, Tendsto (fun K => StochasticCRNLLN.scaled K (X K ω 0)) atTop (𝓝 v₀))
    (hx : M.IsSolution x) (hx0 : x 0 = v₀) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂Pr,
      TendstoUniformlyOn (fun K t => StochasticCRNLLN.scaled K (X K ω t)) x atTop (Icc 0 T)
    := by
  classical
  have hcl := ae_all_iff.mpr hchain
  have hsl := ae_all_iff.mpr (fun r => poisson_integer_limit (hY r))
  have hmon := ae_all_iff.mpr (fun r => (hY r).ae_monotone)
  filter_upwards [hcl, hsl, hmon, hinit] with ω hpath hclocklim hmono hinitial
  have hode := hx.toCRN
  have hxc : ContinuousOn x (Icc 0 T) := hode.continuousOn.mono fun t ht => ht.1
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  have hR₀0 : 0 ≤ R₀ := (norm_nonneg _).trans (hR₀ 0 ⟨le_rfl, hT.le⟩)
  let R : ℝ := R₀ + 1
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have htube : ∀ s ∈ Icc 0 T, ∀ u : Trait G P Z W → ℝ,
      l1Norm (u - x s) < 1 → u ∈ Metric.closedBall 0 R := by
    intro s hs u hu
    rw [mem_closedBall_zero_iff]
    calc ‖u‖ = ‖x s + (u - x s)‖ := by rw [add_sub_cancel]
      _ ≤ ‖x s‖ + ‖u - x s‖ := norm_add_le _ _
      _ ≤ R₀ + 1 := add_le_add (hR₀ s hs) ((norm_le_l1Norm _).trans hu.le)
  have hxR : ∀ s ∈ Icc 0 T, x s ∈ Metric.closedBall 0 R := fun s hs =>
    htube s hs (x s) (by simp [l1Norm])
  have h0R : (0 : Trait G P Z W → ℝ) ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall_self hR
  have hLip : ∀ r, ∃ c, LipschitzOnWith c (M.rate r) (Metric.closedBall 0 R) := fun r =>
    (M.locallyLipschitz_rate r).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall _ _)
  choose c hc using hLip
  let L : ℝ := ∑ r, (c r : ℝ)
  have hL : 0 ≤ L := Finset.sum_nonneg fun r _ => (c r).2
  have hcL : ∀ r, (c r : ℝ) ≤ L := fun r =>
    Finset.single_le_sum (fun r _ => (c r).2) (Finset.mem_univ r)
  have hdiff : ∀ r, ∀ u ∈ Metric.closedBall 0 R, ∀ v ∈ Metric.closedBall 0 R,
      |M.rate r u - M.rate r v| ≤ L * l1Norm (u - v) := by
    intro r u hu v hv
    have hd := (hc r).dist_le_mul u hu v hv
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul (hcL r) (norm_le_l1Norm _) (norm_nonneg _) hL)
  let B : ℝ := ∑ r, |M.rate r 0| + L * R
  have hB : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg hL hR)
  have hbd : ∀ r, ∀ u ∈ Metric.closedBall 0 R, M.rate r u ≤ B := by
    intro r u hu
    have hd := (hc r).dist_le_mul u hu 0 h0R
    rw [Real.dist_eq, dist_zero_right] at hd
    have huR : ‖u‖ ≤ R := mem_closedBall_zero_iff.mp hu
    have hr : |M.rate r 0| ≤ ∑ r, |M.rate r 0| :=
      Finset.single_le_sum (fun r _ => abs_nonneg (M.rate r 0)) (Finset.mem_univ r)
    have hm := mul_le_mul (hcL r) huR (norm_nonneg _) hL
    dsimp [B]
    linarith [le_abs_self (M.rate r u - M.rate r 0), le_abs_self (M.rate r 0)]
  have hβx : ∀ r, ContinuousOn (fun s => M.rate r (x s)) (Icc 0 T) := fun r =>
    (hc r).continuousOn.comp hxc fun s hs => hxR s hs
  have hd0 : Tendsto (fun K => deviation K (X K ω) x 0) atTop (𝓝 0) := by
    have hi : Tendsto (fun K => scaled K (X K ω 0)) atTop (𝓝 (x 0)) := hx0.symm ▸ hinitial
    have hsum := tendsto_finsetSum Finset.univ (fun i _ =>
      ((((continuous_apply i).tendsto (x 0)).comp hi).sub_const (x 0 i)).abs)
    simpa [deviation, l1Norm] using hsum
  let Zs : ℝ := stoichNorm M.network
  have hZ : 0 ≤ Zs := stoichNorm_nonneg M.network
  let E : ℝ := Real.exp (L * Zs * T)
  have hE : 0 < E := Real.exp_pos _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ : ℝ := min 1 ε
  have hδ : 0 < δ := lt_min one_pos hε
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε := min_le_right _ _
  let δ₀ : ℝ := δ / (4 * E)
  have hδ₀ : 0 < δ₀ := div_pos hδ (by linarith)
  let η : ℝ := δ / (4 * (Zs * E + 2 * Zs + 1))
  have hden : 0 < 4 * (Zs * E + 2 * Zs + 1) := by nlinarith [mul_nonneg hZ hE.le]
  have hη : 0 < η := div_pos hδ hden
  have hηZ : η * (Zs * E + 2 * Zs) ≤ δ / 4 := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    nlinarith [mul_nonneg hZ hE.le]
  have hev : ∀ᶠ K : ℕ in atTop, ∀ r, ∀ a ∈ Icc 0 ((B + 1) * T),
      |(Y r (Real.toNNReal (K * a)) ω : ℝ) / K - a| ≤ η := by
    apply eventually_all.mpr
    intro r
    exact clock_uniform_bound (fun t => Y r t ω) (hmono r) (hclocklim r)
      (mul_nonneg (by linarith) hT.le) hη
  filter_upwards [eventually_gt_atTop (0 : ℕ), hd0.eventually (gt_mem_nhds hδ₀), hev]
    with K hK hdev0 hclock
  intro t ht
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hK
  have hscale : ∀ r z, (M.chain K).propensity r z / K = M.rate r (scaled K z) := by
    intro r z
    simp [Params.chain, Params.countRate, hKr]
  have hrate : ∀ r, ∀ s ∈ Icc 0 T, ∀ z : Trait G P Z W → ℕ,
      l1Norm (scaled K z - x s) < δ →
      |(M.chain K).propensity r z / K - M.rate r (x s)| ≤
        0 + L * l1Norm (scaled K z - x s) := by
    intro r s hs z hz
    rw [hscale, zero_add]
    exact hdiff r _ (htube s hs _ (hz.trans_le hδ1)) _ (hxR s hs)
  have hbound : ∀ r, ∀ s ∈ Icc 0 T, ∀ z : Trait G P Z W → ℕ,
      l1Norm (scaled K z - x s) < δ → (M.chain K).propensity r z / K ≤ B := by
    intro r s hs z hz
    rw [hscale]
    exact hbd r _ (htube s hs _ (hz.trans_le hδ1))
  have hsmall : (deviation K (X K ω) x 0 + stoichNorm (M.chain K).network * (η + 0 * T)) *
      Real.exp (L * stoichNorm (M.chain K).network * T) +
        2 * η * stoichNorm (M.chain K).network < δ := by
    change (deviation K (X K ω) x 0 + Zs * (η + 0 * T)) * E + 2 * η * Zs < δ
    have hd : deviation K (X K ω) x 0 * (4 * E) < δ :=
      (lt_div_iff₀ (by linarith)).mp hdev0
    have heq : (deviation K (X K ω) x 0 + Zs * (η + 0 * T)) * E + 2 * η * Zs =
        deviation K (X K ω) x 0 * E + η * (Zs * E + 2 * Zs) := by ring
    rw [heq]
    linarith
  have hb := (hpath K).deviation_le hK hode hT.le hL hη.le (le_refl 0) hB
    hβx hrate hbound hclock hsmall t ht
  have hAt : 0 ≤ deviation K (X K ω) x 0 + Zs * η :=
    add_nonneg (deviation_nonneg _ _ _ _) (mul_nonneg hZ hη.le)
  have hexp : Real.exp (L * Zs * t) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hL hZ))
  have hfinal : deviation K (X K ω) x t < δ := by
    change deviation K (X K ω) x t ≤
      (deviation K (X K ω) x 0 + Zs * (η + 0 * T)) * Real.exp (L * Zs * t) at hb
    change (deviation K (X K ω) x 0 + Zs * (η + 0 * T)) * E + 2 * η * Zs < δ at hsmall
    simp only [zero_mul, add_zero] at hb hsmall
    have hm := mul_le_mul_of_nonneg_left hexp hAt
    have hzη : 0 ≤ 2 * η * Zs := by positivity
    linarith
  rw [dist_comm, dist_eq_norm]
  exact (norm_le_l1Norm _).trans_lt (hfinal.trans_le hδε)


end Domains.Biology.CancerGenomics.StochasticImmunotherapyAeTendstoUniformlyOn
