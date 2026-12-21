/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StochasticFoodChain.MinorizationCore
import all Domains.Biology.Ecology.StochasticFoodChain.GaussianBox
public import Domains.Biology.Ecology.StochasticFoodChain.Markov
public import Mathlib

/-!
# Common minorization on compacts for the food chain transition law

No Girsanov theorem is needed: the Brownian path on `[0, t₀]` is split into the Brownian bridge
and the independent endpoint `B t₀ ~ N(0, t₀ I)`; the endpoint enters the noise as the constant
drift `(t / t₀) Γᵀ B t₀`, and averaging over it against its Gaussian density gives the
minorization through the deterministic core `MinorCore.core`.
-/

@[expose] public section

open Domains.Biology.Ecology.StochasticFoodChain


open MeasureTheory ProbabilityTheory Filter Set WantedExt.Biology.StochasticFoodChainWanted Matrix
open scoped NNReal ENNReal Topology

namespace Domains.Biology.Ecology.StochasticFoodChain.Minorization
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/- The Brownian bridge on `[0, t₀]` is independent of the endpoint `B t₀`. -/
lemma indepFun_bridge {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {t₀ : ℝ≥0} (ht₀ : 0 < t₀) :
    IndepFun (fun ω (t : Set.Iic t₀) => B t ω - ((t : ℝ) / t₀) * B t₀ ω)
      (fun ω (_ : Unit) => B t₀ ω) P := by
  have mX t := hB.aemeasurable t
  have hprob := hB.isGaussianProcess.isProbabilityMeasure
  apply IsGaussianProcess.indepFun_of_covariance_eq_zero
    (X := fun (t : Set.Iic t₀) ω => B t ω - ((t : ℝ) / t₀) * B t₀ ω)
    (Y := fun (_ : Unit) ω => B t₀ ω)
  · apply hB.isGaussianProcess.of_isGaussianProcess
    rintro (⟨t, ht⟩ | u)
    · exact ⟨{t, t₀},
        { toFun x := x ⟨t, by simp⟩ - ((t : ℝ) / t₀) * x ⟨t₀, by simp⟩
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring }, by simp⟩
    · exact ⟨{t₀},
        { toFun x := x ⟨t₀, by simp⟩
          map_add' x y := by simp
          map_smul' c x := by simp }, by simp⟩
  · exact fun t => (mX t).sub ((mX t₀).const_mul _)
  · exact fun _ => mX t₀
  · rintro ⟨t, ht⟩ u
    have hLp (s : ℝ≥0) := (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    simp only
    rw [covariance_fun_sub_left (hLp t) ((hLp t₀).const_mul _) (hLp t₀),
      covariance_const_mul_left, hB.covariance_eval, hB.covariance_eval,
      min_eq_left (show t ≤ t₀ from ht), min_self]
    have : (t₀ : ℝ) ≠ 0 := by exact_mod_cast ht₀.ne'
    field_simp
    ring

variable {n : ℕ}

/- Vector form: the bridges of all coordinates on a countable `D ⊆ [0, t₀]` are independent of
the vector of endpoints. -/
lemma indepFun_bridge_endpoint [IsProbabilityMeasure P] {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ l, IsBrownianReal (B l) P) (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P)
    {t₀ : ℝ≥0} (ht₀ : 0 < t₀) {D : Set ℝ≥0} (hD : D.Countable) (hDt : D ⊆ Set.Icc 0 t₀) :
    IndepFun (fun ω (l : Fin n) (d : D) => B l d ω - ((d : ℝ) / t₀) * B l t₀ ω)
      (fun ω (l : Fin n) => B l t₀ ω) P := by
  have : Countable D := hD.to_subtype
  have mB : ∀ l t, AEMeasurable (B l t) P := fun l t => (hB l).aemeasurable t
  refine FoodChainMarkov.indepFun_pi_of_iIndepFun_pair
    (f := fun l ω (d : D) => B l d ω - ((d : ℝ) / t₀) * B l t₀ ω) (g := fun l ω => B l t₀ ω)
    (fun l => AEMeasurable.of_eval fun d => (mB l d).sub ((mB l t₀).const_mul _))
    (fun l => mB l t₀) ?_ (fun l => ?_)
  · refine hBindep.comp (fun _ (p : ℝ≥0 → ℝ) =>
      ((fun d : D => p d - ((d : ℝ) / t₀) * p t₀), p t₀)) (fun _ => ?_)
    refine Measurable.prodMk (Measurable.of_eval fun d => ?_) (measurable_pi_apply _)
    exact (measurable_pi_apply _).sub ((measurable_pi_apply _).const_mul _)
  · have h := indepFun_bridge (hB l).toIsPreBrownianReal ht₀
    have hr : Measurable (fun (q : Set.Iic t₀ → ℝ) (d : D) => q ⟨d, (hDt d.2).2⟩) :=
      Measurable.of_eval fun d => measurable_pi_apply _
    exact h.comp hr (measurable_pi_apply ())

/- The law of the vector of endpoints is the product of centred Gaussians of variance `t₀`. -/
lemma map_endpoint {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ l, IsBrownianReal (B l) P) (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P)
    (t₀ : ℝ≥0) :
    P.map (fun ω (l : Fin n) => B l t₀ ω) = Measure.pi (fun _ : Fin n => gaussianReal 0 t₀) := by
  have hi : iIndepFun (fun l ω => B l t₀ ω) P :=
    hBindep.comp (fun _ (p : ℝ≥0 → ℝ) => p t₀) (fun _ => measurable_pi_apply _)
  rw [hi.map_fun_eq_pi_map (fun l => (hB l).aemeasurable t₀)]
  congr 1
  funext l
  exact ((hB l).toIsPreBrownianReal.hasLaw_eval t₀).map_eq

/- The bridge part of the noise, as a path (frozen after `t₀`). -/
noncomputable def wbrPath (Γ : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0)
    (ω : Ω) : ℝ≥0 → Fin n → ℝ :=
  fun t k => ∑ l, Γ l k * (B l (min t t₀) ω - (((min t t₀ : ℝ≥0) : ℝ) / t₀) * B l t₀ ω)

open FoodChainFlow MinorCore in
/- **Bridge–endpoint decomposition of the transition law.** For a start in the closed orthant,
the transition law at `t₀` is the `P`-average over the bridge of the Gaussian probability that
the endpoint `ζ`, entering as the constant drift `Γᵀ ζ`, takes the path into `A`. -/
theorem transitionLaw_eq_lintegral [IsProbabilityMeasure P] {a : Coefficients n}
    {Γ : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → State n → Ω → State n}
    (hB : ∀ l, IsBrownianReal (B l) P) (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P)
    (hX : IsFoodChain P a Γ B X) {x : State n} (hx : x ∈ closedOrthant n) {t₀ : ℝ≥0}
    (ht₀ : 0 < t₀) {A : Set (State n)} (hA : MeasurableSet A) :
    transitionLaw P X t₀ x A = ∫⁻ ω, Measure.pi (fun _ : Fin n => gaussianReal 0 t₀)
      {ζ | flow a Γ x (pathOf (wbrPath Γ B t₀ ω) t₀ (Γᵀ *ᵥ ζ)) t₀ ∈ A} ∂P := by
  obtain ⟨D, hD, hDt, G, hG, hfac⟩ := FoodChainFlow.hmeas a Γ t₀
  have : Countable D := hD.to_subtype
  have ht₀' : (t₀ : ℝ) ≠ 0 := by exact_mod_cast ht₀.ne'
  set β : Ω → Fin n → D → ℝ := fun ω l d => B l d ω - ((d : ℝ) / t₀) * B l t₀ ω with hβ
  set ξ : Ω → Fin n → ℝ := fun ω l => B l t₀ ω with hξ
  set H : (Fin n → D → ℝ) × (Fin n → ℝ) → State n :=
    fun p => G (x, fun d k => ∑ l, Γ l k * (p.1 l d + ((d : ℝ) / t₀) * p.2 l)) with hH
  have hHm : Measurable H := by
    refine hG.comp (measurable_const.prodMk (Measurable.of_eval fun d => Measurable.of_eval
      fun k => Finset.measurable_sum _ fun l _ => measurable_const.mul ?_))
    have h1 : Measurable fun p : (Fin n → D → ℝ) × (Fin n → ℝ) => p.1 l d :=
      (measurable_pi_apply d).comp ((measurable_pi_apply l).comp measurable_fst)
    have h2 : Measurable fun p : (Fin n → D → ℝ) × (Fin n → ℝ) => p.2 l :=
      (measurable_pi_apply l).comp measurable_snd
    exact h1.add (measurable_const.mul h2)
  have mB : ∀ l t, AEMeasurable (B l t) P := fun l t => (hB l).aemeasurable t
  have hβm : AEMeasurable β P := AEMeasurable.of_eval fun l => AEMeasurable.of_eval fun d =>
    (mB l d).sub ((mB l t₀).const_mul _)
  have hξm : AEMeasurable ξ P := AEMeasurable.of_eval fun l => mB l t₀
  -- identity 1: the actual noise
  have hid1 : ∀ ω, flow a Γ x (FoodChainFlow.noise Γ B ω) t₀ = H (β ω, ξ ω) := by
    intro ω
    rw [hfac]
    simp only [hH, hβ, hξ]
    congr 2
    funext d k
    simp only [FoodChainFlow.noise]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  -- identity 2: the shifted bridge path
  have hid2 : ∀ ω ζ, flow a Γ x (pathOf (wbrPath Γ B t₀ ω) t₀ (Γᵀ *ᵥ ζ)) t₀ = H (β ω, ζ) := by
    intro ω ζ
    rw [hfac]
    simp only [hH, hβ]
    congr 2
    funext d k
    have hd : (d : ℝ≥0) ≤ t₀ := (hDt d.2).2
    simp only [pathOf, wbrPath, min_eq_left hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  -- the law computation
  have hXm : Measurable (X t₀ x) :=
    hX.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hae := FoodChainMarkov.ae_flow_eq (flow a Γ) (fun w x y hw hx hy =>
    FoodChainFlow.hid a Γ w x y hw hx hy) hB hX hx
  have hS : MeasurableSet (H ⁻¹' A) := hHm hA
  have hind := indepFun_bridge_endpoint hB hBindep ht₀ hD hDt
  have hprod : P.map (fun ω => (β ω, ξ ω)) = (P.map β).prod (P.map ξ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hβm hξm).mp hind
  calc transitionLaw P X t₀ x A = P (X t₀ x ⁻¹' A) := Measure.map_apply hXm hA
    _ = P ((fun ω => (β ω, ξ ω)) ⁻¹' (H ⁻¹' A)) := by
        refine measure_congr ?_
        filter_upwards [hae] with ω hω
        change (X t₀ x ω ∈ A) ↔ (H (β ω, ξ ω) ∈ A)
        rw [← hid1 ω, hω t₀]
    _ = P.map (fun ω => (β ω, ξ ω)) (H ⁻¹' A) := (Measure.map_apply₀ (hβm.prodMk hξm)
        hS.nullMeasurableSet).symm
    _ = ((P.map β).prod (P.map ξ)) (H ⁻¹' A) := by rw [hprod]
    _ = ∫⁻ b, (P.map ξ) (Prod.mk b ⁻¹' (H ⁻¹' A)) ∂(P.map β) := Measure.prod_apply hS
    _ = ∫⁻ ω, (P.map ξ) (Prod.mk (β ω) ⁻¹' (H ⁻¹' A)) ∂P :=
        lintegral_map' (measurable_measure_prodMk_left hS).aemeasurable hβm
    _ = _ := by
        rw [show P.map ξ = Measure.pi (fun _ : Fin n => gaussianReal 0 t₀) from
          map_endpoint hB hBindep t₀]
        refine lintegral_congr fun ω => ?_
        congr 1
        ext ζ
        simp only [mem_preimage, mem_ofPred_eq, hid2]

/- Sup-norm bound for a matrix acting on vectors. -/
lemma norm_mulVec_le (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖M *ᵥ v‖ ≤ (∑ i, ∑ j, |M i j|) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ j, M i j * v j| ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs (v j)).symm.le.trans (norm_le_pi_norm v j)) (abs_nonneg _)
    _ = (∑ j, |M i j|) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ (∑ i, ∑ j, |M i j|) * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)

/- The small-noise events: all coordinates stay within `lam` at rational times `≤ 1/(m+1)`. -/
def smallEvent (B : Fin n → ℝ≥0 → Ω → ℝ) (lam : ℝ) (m : ℕ) : Set Ω :=
  {ω | ∀ l, ∀ q : ℚ, 0 ≤ q → (q : ℝ) ≤ 1 / (m + 1) → |B l (q : ℝ).toNNReal ω| ≤ lam}

omit [MeasurableSpace Ω] in
lemma smallEvent_mono (B : Fin n → ℝ≥0 → Ω → ℝ) (lam : ℝ) :
    Monotone (smallEvent B lam) := by
  intro m m' hmm' ω hω l q hq hq'
  refine hω l q hq (hq'.trans ?_)
  have : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

omit [MeasurableSpace Ω] in
/- Good paths are in some small-noise event. -/
lemma mem_iUnion_smallEvent {B : Fin n → ℝ≥0 → Ω → ℝ} {lam : ℝ} (hlam : 0 < lam) {ω : Ω}
    (hc : ∀ l, Continuous fun t => B l t ω) (h0 : ∀ l, B l 0 ω = 0) :
    ω ∈ ⋃ m, smallEvent B lam m := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ≥0), ∀ l, |B l s ω| < lam := by
    refine Filter.eventually_all.mpr fun l => ?_
    have := ((hc l).tendsto 0)
    rw [h0 l] at this
    have hball : Metric.ball (0 : ℝ) lam ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hlam
    filter_upwards [this hball] with s hs
    simpa [Real.dist_eq] using hs
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine mem_iUnion.mpr ⟨m, fun l q hq hq' => (hεs ?_ l).le⟩
  rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, Real.coe_toNNReal _ (by exact_mod_cast hq),
    abs_of_nonneg (by exact_mod_cast hq)]
  exact hq'.trans_lt hm

omit [MeasurableSpace Ω] in
/- On a small-noise event, continuous paths stay within `lam` up to time `1/(m+1)`. -/
lemma abs_le_of_mem_smallEvent {B : Fin n → ℝ≥0 → Ω → ℝ} {lam : ℝ} {m : ℕ} {ω : Ω}
    (hω : ω ∈ smallEvent B lam m) (hc : ∀ l, Continuous fun t => B l t ω)
    (h0 : ∀ l, B l 0 ω = 0) (hlam : 0 ≤ lam) (l : Fin n) {s : ℝ≥0}
    (hs : (s : ℝ) ≤ 1 / (m + 1)) : |B l s ω| ≤ lam := by
  by_contra hcon
  push Not at hcon
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with h | h
  · rw [← h, h0 l, abs_zero] at hcon; linarith
  have hopen : ∀ᶠ s' in 𝓝 s, lam < |B l s' ω| :=
    ((continuous_abs.comp (hc l)).continuousAt).eventually (lt_mem_nhds hcon)
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.mp hopen
  have hs0 : (0 : ℝ) < s := by exact_mod_cast h
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((s : ℝ) - ε) < s from
    max_lt hs0 (by linarith))
  have hq0 : (0 : ℝ) ≤ q := (le_max_left _ _).trans hq1.le
  have := hω l q (by exact_mod_cast hq0) (hq2.le.trans hs)
  refine absurd this (not_le.mpr (hεs ?_))
  rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0, abs_sub_lt_iff]
  constructor <;> linarith [le_max_right 0 ((s : ℝ) - ε)]

/- Coordinatewise exponential. -/
noncomputable def expv (z : Fin n → ℝ) : State n := fun k => Real.exp (z k)

lemma measurable_expv : Measurable (expv (n := n)) :=
  Measurable.of_eval fun k => Real.measurable_exp.comp (measurable_pi_apply k)

open FoodChainFlow MinorCore in
/- **Gaussian average of the deterministic core.** With the endpoint `ζ ~ N(0, t₀ I)` entering as
the drift `Γᵀ ζ`, the probability of landing in `A` is at least an explicit constant times the
Lebesgue measure of `log A` in the unit ball. -/
lemma gauss_lower {a : Coefficients n} (ha : a.Positive) {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : IsUnit Γᵀ.det) {K : Set (State n)} {mK : ℝ} (hmK : ∀ x ∈ K, ‖logv x‖ ≤ mK)
    (hKo : K ⊆ openOrthant n) {t₀ : ℝ≥0} (ht₀ : 0 < t₀) {w : ℝ≥0 → Fin n → ℝ}
    (hw : Continuous w) (hw0 : w 0 = 0)
    (hcore : ∀ x ∈ K, ∀ A' : Set (Fin n → ℝ),
      ((3 / 2 : ℝ≥0∞) ^ n)⁻¹ * volume (A' ∩ Metric.closedBall 0 1) ≤
        volume (Metric.closedBall (-logv x) 4 ∩ psi a Γ x w t₀ ⁻¹' A'))
    {x : State n} (hx : x ∈ K) (A : Set (State n)) :
    ((gaussianPDFReal 0 t₀ ((∑ i, ∑ j, |(Γᵀ)⁻¹ i j|) * (mK + 4))).toNNReal ^ n : ℝ≥0∞) *
        (ENNReal.ofReal |(Γᵀ.det)⁻¹| *
          (((3 / 2 : ℝ≥0∞) ^ n)⁻¹ * volume (expv ⁻¹' A ∩ Metric.closedBall 0 1))) ≤
      Measure.pi (fun _ : Fin n => gaussianReal 0 t₀)
        {ζ | flow a Γ x (pathOf w t₀ (Γᵀ *ᵥ ζ)) t₀ ∈ A} := by
  set R := (∑ i, ∑ j, |(Γᵀ)⁻¹ i j|) * (mK + 4)
  set Su := Metric.closedBall (-logv x) 4 ∩ psi a Γ x w t₀ ⁻¹' (expv ⁻¹' A)
  set L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' Γᵀ
  set T := L ⁻¹' Su
  have hxpos : ∀ k, 0 < x k := hKo hx
  have hxc : x ∈ closedOrthant n := fun k => (hxpos k).le
  -- `T` lands in `A`
  have hTA : T ⊆ {ζ | flow a Γ x (pathOf w t₀ (Γᵀ *ᵥ ζ)) t₀ ∈ A} := by
    intro ζ hζ
    have h := hζ.2
    simp only [mem_preimage] at h
    have hsol := isSolution_flow ha (continuous_pathOf hw t₀ (Γᵀ *ᵥ ζ))
      (pathOf_zero hw0 t₀ _) hxc (Γ := Γ)
    have hpos : ∀ k, 0 < flow a Γ x (pathOf w t₀ (Γᵀ *ᵥ ζ)) t₀ k :=
      fun k => ((hsol.2.2 t₀ k).2 (hxpos k)).1
    have heq : expv (psi a Γ x w t₀ (L ζ)) = flow a Γ x (pathOf w t₀ (Γᵀ *ᵥ ζ)) t₀ := by
      funext k
      simp only [expv, psi, L, Matrix.toLin'_apply]
      exact Real.exp_log (hpos k)
    change flow a Γ x (pathOf w t₀ (Γᵀ *ᵥ ζ)) t₀ ∈ A
    rw [← heq]; exact h
  -- `T` sits in the box of radius `R`
  have hTbox : T ⊆ Set.pi univ fun _ : Fin n => Icc (-R) R := by
    intro ζ hζ
    have h1 := hζ.1
    simp only [Metric.mem_closedBall, dist_eq_norm, L, Matrix.toLin'_apply]
      at h1
    have hn1 : ‖Γᵀ *ᵥ ζ‖ ≤ mK + 4 := by
      have := norm_le_norm_add_norm_sub' (Γᵀ *ᵥ ζ) (-logv x)
      rw [norm_neg] at this
      linarith [hmK x hx]
    have hinv : (Γᵀ)⁻¹ *ᵥ (Γᵀ *ᵥ ζ) = ζ := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΓ, Matrix.one_mulVec]
    have hn2 : ‖ζ‖ ≤ R := by
      have := norm_mulVec_le (Γᵀ)⁻¹ (Γᵀ *ᵥ ζ)
      rw [hinv] at this
      exact this.trans (mul_le_mul_of_nonneg_left hn1 (by positivity))
    intro l _
    have := (Real.norm_eq_abs (ζ l)).symm.le.trans ((norm_le_pi_norm ζ l).trans hn2)
    exact abs_le.mp this
  -- Gaussian lower bound
  have hv : (t₀ : ℝ≥0) ≠ 0 := ht₀.ne'
  have hG := MinorProb.gaussian_pi_ge n t₀ hv R
  have hdet : LinearMap.det L = Γᵀ.det := LinearMap.det_toLin' _
  have hdet0 : LinearMap.det L ≠ 0 := by rw [hdet]; exact hΓ.ne_zero
  have hvolT : volume T = ENNReal.ofReal |(Γᵀ.det)⁻¹| * volume Su := by
    rw [← hdet]; exact Measure.addHaar_preimage_linearMap volume hdet0 Su
  calc ((gaussianPDFReal 0 t₀ R).toNNReal ^ n : ℝ≥0∞) *
        (ENNReal.ofReal |(Γᵀ.det)⁻¹| *
          (((3 / 2 : ℝ≥0∞) ^ n)⁻¹ * volume (expv ⁻¹' A ∩ Metric.closedBall 0 1)))
      ≤ ((gaussianPDFReal 0 t₀ R).toNNReal ^ n : ℝ≥0∞) * volume T := by
        rw [hvolT]
        gcongr
        exact hcore x hx _
    _ = (((gaussianPDFReal 0 t₀ R).toNNReal ^ n) •
          (volume.restrict (Set.pi univ fun _ : Fin n => Icc (-R) R))) T := by
        rw [smul_apply, ENNReal.smul_def, smul_eq_mul,
          Measure.restrict_apply' (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
          inter_eq_left.mpr hTbox]
        push_cast; rfl
    _ ≤ Measure.pi (fun _ : Fin n => gaussianReal 0 t₀) T := hG T
    _ ≤ _ := measure_mono hTA

open FoodChainFlow MinorCore in
/- **Common minorization on compacts (`PosDef` case).** For every compact `K` in the open
orthant there are a time `t₀ > 0`, a constant `c > 0` and **one** probability measure `ν`
(the image under `exp` of normalized Lebesgue measure on the unit ball of log-states) such that
`transitionLaw P X t₀ x ≥ c • ν` for **every** `x ∈ K`. The constants depend only on `K`:
the statement quantifies `∃ t₀ c ν` before `∀ x ∈ K`, so an `x`-dependent constant would not
typecheck. The small-noise event of the Brownian bridge used in the proof is chosen before `x`
as well. No change of measure is used: the bridge–endpoint decomposition replaces Girsanov's
theorem. -/
theorem minorization [IsProbabilityMeasure P] (hn : 0 < n) {a : Coefficients n}
    (ha : a.Positive) {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hPD : (WantedExt.Biology.StochasticFoodChainWanted.covariance Γ).PosDef)
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ l, IsBrownianReal (B l) P)
    (hBindep : iIndepFun (fun k ω => fun t => B k t ω) P) {X : ℝ≥0 → State n → Ω → State n}
    (hX : IsFoodChain P a Γ B X) {K : Set (State n)} (hK : IsCompact K)
    (hKo : K ⊆ openOrthant n) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ ν : Measure (State n), IsProbabilityMeasure ν ∧
      ∀ x ∈ K, ∀ A, MeasurableSet A → ENNReal.ofReal c * ν A ≤ transitionLaw P X t₀ x A := by
  -- invertibility of `Γᵀ`
  have hΓ : IsUnit Γᵀ.det := by
    have h := hPD.det_pos
    simp only [WantedExt.Biology.StochasticFoodChainWanted.covariance, Matrix.det_mul,
      Matrix.det_transpose] at h
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h)
  obtain ⟨mK, hmK, tbar, htbar, hcore⟩ := core ha Γ hn hK hKo
  -- the small-noise threshold
  set CΓ : ℝ := ∑ l, ∑ k, |Γ l k|
  have hCΓ : 0 ≤ CΓ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set lam : ℝ := 1 / (4 * (CΓ + 1))
  have hlam : 0 < lam := by positivity
  -- good paths
  set G0 : Set Ω := {ω | ∀ l, Continuous (fun t => B l t ω) ∧ B l 0 ω = 0}
  have hG0 : ∀ᵐ ω ∂P, ω ∈ G0 := by
    have h1 : ∀ᵐ ω ∂P, ∀ l, Continuous (fun t => B l t ω) := ae_all_iff.2 fun l => (hB l).cont
    have h2 : ∀ᵐ ω ∂P, ∀ l, B l 0 ω = 0 :=
      ae_all_iff.2 fun l => (hB l).toIsPreBrownianReal.eval_zero_ae_eq_zero
    filter_upwards [h1, h2] with ω h1 h2 using fun l => ⟨h1 l, h2 l⟩
  have hG0c : P G0ᶜ = 0 := by
    have := ae_iff.mp hG0; simpa [Set.compl_def] using this
  -- a small-noise event of probability > 1/2
  have hU : P (⋃ m, smallEvent B lam m) = 1 := by
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) ≤ P G0 := by
          have := measure_univ_le_add_compl (μ := P) G0
          rwa [measure_univ, hG0c, add_zero] at this
      _ ≤ _ := measure_mono fun ω hω => mem_iUnion_smallEvent hlam (fun l => (hω l).1)
          (fun l => (hω l).2)
  have htend := tendsto_measure_iUnion_atTop (μ := P) (smallEvent_mono B lam)
  rw [hU] at htend
  obtain ⟨m0, hm0⟩ := (htend.eventually (lt_mem_nhds (show (1 / 2 : ℝ≥0∞) < 1 by
    norm_num))).exists
  -- the time
  set h0 : ℝ := 1 / (m0 + 1)
  have hh0 : 0 < h0 := by positivity
  set t₀ : ℝ≥0 := min tbar h0.toNNReal
  have ht₀ : 0 < t₀ := lt_min htbar (Real.toNNReal_pos.mpr hh0)
  have ht₀h : (t₀ : ℝ) ≤ h0 := by
    have := (NNReal.coe_le_coe.mpr (min_le_right tbar h0.toNNReal))
    rwa [Real.coe_toNNReal _ hh0.le] at this
  have ht₀bar : t₀ ≤ tbar := min_le_left _ _
  -- the good event and its null-measurability
  set E' := smallEvent B lam m0 ∩ G0
  have hG0m : NullMeasurableSet G0 P := by
    simpa using (NullMeasurableSet.of_null hG0c).compl
  have hEm : NullMeasurableSet (smallEvent B lam m0) P := by
    have : smallEvent B lam m0 = ⋂ l, ⋂ q : ℚ, {ω | 0 ≤ q → (q : ℝ) ≤ 1 / (m0 + 1) →
        |B l (q : ℝ).toNNReal ω| ≤ lam} := by
      ext ω; simp [smallEvent]
    rw [this]
    refine NullMeasurableSet.iInter fun l => NullMeasurableSet.iInter fun q => ?_
    by_cases hq : 0 ≤ q ∧ (q : ℝ) ≤ 1 / (m0 + 1)
    · have : {ω | 0 ≤ q → (q : ℝ) ≤ 1 / (m0 + 1) → |B l (q : ℝ).toNNReal ω| ≤ lam} =
          (fun ω => B l (q : ℝ).toNNReal ω) ⁻¹' {y | |y| ≤ lam} := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage]
        exact ⟨fun h => h hq.1 hq.2, fun h _ _ => h⟩
      rw [this]
      exact ((hB l).aemeasurable _).nullMeasurable (measurableSet_le continuous_abs.measurable
        measurable_const)
    · have : {ω | 0 ≤ q → (q : ℝ) ≤ 1 / (m0 + 1) → |B l (q : ℝ).toNNReal ω| ≤ lam} = univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        intro h1 h2; exact absurd ⟨h1, h2⟩ hq
      rw [this]; exact MeasurableSet.univ.nullMeasurableSet
  have hE'm : NullMeasurableSet E' P := hEm.inter hG0m
  have hPE' : P E' = P (smallEvent B lam m0) := measure_inter_conull hG0c
  -- the reference measure
  set B1 : Set (Fin n → ℝ) := Metric.closedBall 0 1
  have hvB1 : volume B1 = ENNReal.ofReal (2 ^ n) := by
    rw [Real.volume_pi_closedBall _ zero_le_one, Fintype.card_fin, mul_one]
  have hvB1pos : volume B1 ≠ 0 := by rw [hvB1]; positivity
  have hvB1fin : volume B1 ≠ ⊤ := by rw [hvB1]; exact ENNReal.ofReal_ne_top
  set ν : Measure (State n) := (volume B1)⁻¹ • (volume.restrict B1).map expv
  have hνA : ∀ A, MeasurableSet A → ν A = (volume B1)⁻¹ * volume (expv ⁻¹' A ∩ B1) := by
    intro A hA
    simp only [ν, smul_apply, smul_eq_mul]
    rw [Measure.map_apply measurable_expv hA, Measure.restrict_apply (measurable_expv hA)]
  have hνprob : IsProbabilityMeasure ν := by
    constructor
    rw [hνA univ MeasurableSet.univ, preimage_univ, univ_inter, ENNReal.inv_mul_cancel hvB1pos
      hvB1fin]
  -- the constant
  set R := (∑ i, ∑ j, |(Γᵀ)⁻¹ i j|) * (mK + 4)
  set cE : ℝ≥0∞ := ((gaussianPDFReal 0 t₀ R).toNNReal ^ n : ℝ≥0∞) *
    (ENNReal.ofReal |(Γᵀ.det)⁻¹| * ((3 / 2 : ℝ≥0∞) ^ n)⁻¹)
  have hcE0 : cE ≠ 0 := by
    have h1 : (0 : ℝ) < gaussianPDFReal 0 t₀ R := gaussianPDFReal_pos 0 t₀ R ht₀.ne'
    have h2 : (0 : ℝ) < |(Γᵀ.det)⁻¹| := abs_pos.mpr (inv_ne_zero hΓ.ne_zero)
    simp only [cE, ne_eq, mul_eq_zero, pow_eq_zero_iff', ENNReal.coe_eq_zero, not_or,
      ENNReal.inv_eq_zero]
    refine ⟨fun h => ?_, ?_, ?_⟩
    · exact absurd h.1 (Real.toNNReal_pos.mpr h1).ne'
    · exact (ENNReal.ofReal_pos.mpr h2).ne'
    · exact ENNReal.pow_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hcEfin : cE ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero _
        (by norm_num))))
  set cfin : ℝ≥0∞ := cE * (1 / 2) * volume B1
  have hcfin0 : cfin ≠ 0 := mul_ne_zero (mul_ne_zero hcE0 (by norm_num)) hvB1pos
  have hcfinT : cfin ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hcEfin (by norm_num))
    hvB1fin
  refine ⟨t₀, ht₀, cfin.toReal, ENNReal.toReal_pos hcfin0 hcfinT, ν, hνprob, ?_⟩
  intro x hx A hA
  have hxc : x ∈ closedOrthant n := fun k => (hKo hx k).le
  rw [ENNReal.ofReal_toReal hcfinT, hνA A hA, transitionLaw_eq_lintegral hB hBindep hX hxc ht₀ hA]
  -- pointwise lower bound on the good event
  have hpt : ∀ ω ∈ E', cE * volume (expv ⁻¹' A ∩ B1) ≤
      Measure.pi (fun _ : Fin n => gaussianReal 0 t₀)
        {ζ | flow a Γ x (pathOf (wbrPath Γ B t₀ ω) t₀ (Γᵀ *ᵥ ζ)) t₀ ∈ A} := by
    intro ω hω
    obtain ⟨hsm, hg⟩ := hω
    have hcont : ∀ l, Continuous fun t => B l t ω := fun l => (hg l).1
    have hz : ∀ l, B l 0 ω = 0 := fun l => (hg l).2
    have hwc : Continuous (wbrPath Γ B t₀ ω) := by
      refine continuous_pi fun k => continuous_finsetSum _ fun l _ => continuous_const.mul ?_
      refine ((hcont l).comp (continuous_id.min continuous_const)).sub
        (Continuous.mul ?_ continuous_const)
      exact (NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _
    have hw0 : wbrPath Γ B t₀ ω 0 = 0 := by
      funext k; simp [wbrPath, hz]
    have hbd : ∀ l, ∀ s : ℝ≥0, s ≤ t₀ → |B l s ω| ≤ lam := fun l s hs =>
      abs_le_of_mem_smallEvent hsm hcont hz hlam.le l ((NNReal.coe_le_coe.mpr hs).trans ht₀h)
    have hwb : ∀ s ≤ t₀, ‖wbrPath Γ B t₀ ω s‖ ≤ 1 / 2 := by
      intro s hs
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k => ?_
      rw [Real.norm_eq_abs]
      simp only [wbrPath]
      have hmin : min s t₀ ≤ t₀ := min_le_right _ _
      have hc0 : 0 ≤ ((min s t₀ : ℝ≥0) : ℝ) / t₀ := by positivity
      have hc1 : ((min s t₀ : ℝ≥0) : ℝ) / t₀ ≤ 1 := coef_le_one s t₀
      calc |∑ l, Γ l k * (B l (min s t₀) ω - ((min s t₀ : ℝ≥0) : ℝ) / t₀ * B l t₀ ω)|
          ≤ ∑ l, |Γ l k * (B l (min s t₀) ω - ((min s t₀ : ℝ≥0) : ℝ) / t₀ * B l t₀ ω)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l, |Γ l k| * (2 * lam) := Finset.sum_le_sum fun l _ => by
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |B l (min s t₀) ω - ((min s t₀ : ℝ≥0) : ℝ) / t₀ * B l t₀ ω|
                ≤ |B l (min s t₀) ω| + |((min s t₀ : ℝ≥0) : ℝ) / t₀ * B l t₀ ω| :=
                  abs_sub _ _
              _ ≤ lam + 1 * lam := by
                  refine add_le_add (hbd l _ hmin) ?_
                  rw [abs_mul, abs_of_nonneg hc0]
                  exact mul_le_mul hc1 (hbd l t₀ le_rfl) (abs_nonneg _) zero_le_one
              _ = 2 * lam := by ring
        _ = (∑ l, |Γ l k|) * (2 * lam) := by rw [Finset.sum_mul]
        _ ≤ CΓ * (2 * lam) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc ∑ l, |Γ l k| = ∑ l, ∑ k' ∈ {k}, |Γ l k'| := by simp
              _ ≤ ∑ l, ∑ k', |Γ l k'| := Finset.sum_le_sum fun l _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun _ _ _ => abs_nonneg _)
        _ ≤ 1 / 2 := by
            simp only [lam]
            rw [show CΓ * (2 * (1 / (4 * (CΓ + 1)))) = CΓ / (2 * (CΓ + 1)) by field_simp; ring]
            rw [div_le_iff₀ (by positivity)]
            linarith
    have hc := hcore t₀ ht₀ ht₀bar (wbrPath Γ B t₀ ω) hwc hw0 hwb
    have hgl := gauss_lower ha hΓ hmK hKo ht₀ hwc hw0 hc hx A
    calc cE * volume (expv ⁻¹' A ∩ B1)
        = ((gaussianPDFReal 0 t₀ R).toNNReal ^ n : ℝ≥0∞) *
          (ENNReal.ofReal |(Γᵀ.det)⁻¹| * (((3 / 2 : ℝ≥0∞) ^ n)⁻¹ *
            volume (expv ⁻¹' A ∩ B1))) := by simp only [cE]; ring
      _ ≤ _ := hgl
  -- integrate
  calc cfin * ((volume B1)⁻¹ * volume (expv ⁻¹' A ∩ B1))
      = cE * volume (expv ⁻¹' A ∩ B1) * (1 / 2) := by
        simp only [cfin]
        rw [show cE * (1 / 2) * volume B1 * ((volume B1)⁻¹ * volume (expv ⁻¹' A ∩ B1)) =
          cE * (1 / 2) * (volume B1 * (volume B1)⁻¹) * volume (expv ⁻¹' A ∩ B1) by ring,
          ENNReal.mul_inv_cancel hvB1pos hvB1fin]
        ring
    _ ≤ cE * volume (expv ⁻¹' A ∩ B1) * P E' := by
        rw [hPE']; gcongr; exact hm0.le
    _ = ∫⁻ _ω in E', cE * volume (expv ⁻¹' A ∩ B1) ∂P := by rw [setLIntegral_const]
    _ ≤ ∫⁻ ω in E', Measure.pi (fun _ : Fin n => gaussianReal 0 t₀)
          {ζ | flow a Γ x (pathOf (wbrPath Γ B t₀ ω) t₀ (Γᵀ *ᵥ ζ)) t₀ ∈ A} ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem₀ hE'm] with ω hω using hpt ω hω
    _ ≤ _ := setLIntegral_le_lintegral _ _

end Domains.Biology.Ecology.StochasticFoodChain.Minorization
end
