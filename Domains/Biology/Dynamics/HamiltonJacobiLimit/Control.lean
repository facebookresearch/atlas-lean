/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Conditional
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.ConstSetup
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.ControlHelp
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.NoiseGood
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.IndepBound
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.BFacts
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Identify
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Rate

/-!
# The pathwise control

Draft. Under the hypotheses of the main theorem, for every horizon `T > 0` the interpolated
exponents satisfy `Assembly.PathwiseControl`: on events of probability tending to one they are
bounded, Lipschitz in the trait, have a time modulus, start near `β₀`, and every uniform limit along
such events is a viscosity solution.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology MeasureTheory ProbabilityTheory Asymp Params Interpolation
open MathlibExt.Analysis.ViscositySolution MathlibExt.Probability.Process
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal ENNReal

namespace Control

theorem log_cast (k : ℕ) : Real.log ((k : ℝ) + 2) = Real.log (KK k) := by
  unfold KK; push_cast; rfl

/-- **The pathwise control.** -/
theorem pathwiseControl
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ → ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (n₀ : (k : ℕ) → Ω → Population (m k)) (ξ : (k : ℕ) → Ω → Noise (m k))
    (B : ℕ → Ω → ℝ → C(Trait, ℝ)) (β₀ : C(Trait, ℝ))
    (hcoeff : (∃ L : ℝ≥0, LipschitzWith L b) ∧
      (∃ L : ℝ≥0, LipschitzWith L d) ∧ (∃ L : ℝ≥0, LipschitzWith L p))
    (hnonneg : ∀ x, 0 ≤ b x ∧ 0 ≤ d x ∧ 0 ≤ p x)
    (hsupercritical : ∀ x, d x < b x ∧ 0 < p x)
    (hG : Continuous G ∧ (∀ h, 0 ≤ G h) ∧ (∫ h : ℝ, G h) = 1)
    (hmoments : ∀ a : ℝ, 0 ≤ a → Integrable (fun h => G h * Real.exp (a * |h|)))
    (htails : ∃ R : ℝ, 0 < R ∧ MonotoneOn G (Set.Iic (-R)) ∧
      AntitoneOn G (Set.Ici R))
    (hinitialMeasurable : ∀ k, Measurable (n₀ k))
    (hnoise : ∀ k, HasLaw (ξ k) (JumpHold.inputMeasure
      (jumpKernel (k + 2) (m k) b d p G)) P)
    (hindependent : ∀ k, IndepFun (n₀ k) (ξ k) P)
    (hinterpolation : ∀ k ω t x, B k ω t x = interpolate (m k)
      (fun i => exponent (k + 2)
        (populationPath (k + 2) (m k) b d p G (n₀ k ω) (ξ k ω)
          (t * Real.log (k + 2)) i)) x)
    (hsizeMesh : ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₂ < a₁ ∧
      (∀ k, ∀ᵐ ω ∂P, ∀ i, ((k + 2 : ℕ) : ℝ) ^ a₁ ≤ (n₀ k ω i : ℝ)) ∧
      Tendsto (fun k => ((k + 2 : ℕ) : ℝ) ^ (-a₂ / 4) / spacing (m k)) atTop (𝓝 0) ∧
      Tendsto (fun k => spacing (m k) * Real.log (k + 2)) atTop (𝓝 0))
    (hdiscreteLip : ∃ A : ℝ, 0 < A ∧ Tendsto
      (fun k => P {ω | ∃ i j : Fin ((m k : ℕ+) : ℕ), i ≠ j ∧
        A < |exponent (k + 2) (n₀ k ω i) - exponent (k + 2) (n₀ k ω j)| /
          dist (trait (m k) i) (trait (m k) j)}) atTop (𝓝 0))
    (hinitial : TendstoInMeasure P (fun k ω => B k ω 0) atTop (fun _ => β₀))
    (T : ℝ) (hT : 0 < T) : Assembly.PathwiseControl P T b d p G β₀ B := by
  obtain ⟨D⟩ := MD.exists_data hcoeff hnonneg hsupercritical hG hmoments htails
  obtain ⟨a₁, a₂, ha1, ha, hsize, hs, hδc⟩ := hsizeMesh
  obtain ⟨A, hA, hdl⟩ := hdiscreteLip
  set Bnorm := ‖β₀‖
  set L' := ConstSetup.Lc D A T Bnorm a₁ with hL'
  set M := ConstSetup.Mc D T Bnorm with hM
  set a := ta a₁ a₂ with ha_def
  have hL'0 : 0 ≤ L' := ConstSetup.Lc_nonneg D hA.le hT.le
  obtain ⟨CR, hCR⟩ := Riemann.exists_sum_le D.hGc D.hG0 D.hR₀ hL'0 D.hGr D.hGl (D.hmom L' hL'0)
  have hδc' : Tendsto (fun k => spacing (m k) * Real.log (KK k)) atTop (𝓝 0) := by
    refine hδc.congr' (Eventually.of_forall fun k => ?_); rw [log_cast]
  have hev := ConstSetup.eventually_setup D ha1 ha hs hδc' hT.le (norm_nonneg β₀) hCR
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  obtain ⟨r₀, hr₀pos, hr₀, hPr₀⟩ := Rate.exists_rate P (fun k ω => dist (B k ω 0) β₀)
    (fun ε hε => by
      have := hinitial (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
      refine this.congr (fun k => ?_)
      congr 1; ext ω
      simp only [mem_ofPred_eq, edist_dist]
      exact ENNReal.ofReal_le_ofReal_iff dist_nonneg)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 ((eventually_ge_atTop k₀).and
    ((tendsto_order.1 hr₀).2 1 one_pos))
  set θ := ConstSetup.θc m a₁ a₂ with hθ
  set y := ConstSetup.yc D T Bnorm a₂ with hy
  set Gd : ℕ → Set Ω := fun k => {ω | k₁ ≤ k ∧ (∀ i, KK k ^ a₁ ≤ (n₀ k ω i : ℝ)) ∧
    (∀ i j, i ≠ j → |exponent (k + 2) (n₀ k ω i) - exponent (k + 2) (n₀ k ω j)| ≤
      A * dist (trait (m k) i) (trait (m k) j)) ∧
    dist (B k ω 0) β₀ < r₀ k ∧ ξ k ω ∈ NoiseGood.NG (k + 2) (m k) b d p G ∧
    ξ k ω ∉ GoodEvent.bad (k + 2) (m k) b d p G a M L' (T * Real.log (KK k)) (θ k) (y k)
      (n₀ k ω)} with hGd
  set Cq := 2 * (D.bbar + D.dbar + D.pbar * CR)
  have hB_eq : ∀ k ω t x, B k ω t x =
      interpolate (m k) (BFacts.β (k + 2) (m k) b d p G (n₀ k ω) (ξ k ω) t) x := by
    intro k ω t x
    rw [hinterpolation, log_cast]; rfl
  have hBM : Bnorm + 1 ≤ M := by
    have := ConstSetup.W_nonneg D; have := ConstSetup.pbar_nonneg D
    have := ConstSetup.bbar_nonneg D; have := ConstSetup.dbar_nonneg D
    have h : 0 ≤ ((D.bbar + 2 * D.pbar * D.W) * 2 + 2 * D.dbar) * T :=
      mul_nonneg (by positivity) hT.le
    simp only [hM, ConstSetup.Mc]; linarith
  have hAL : A ≤ L' := by
    have := ConstSetup.W_nonneg D; have := ConstSetup.pbar_nonneg D
    have := ConstSetup.bbar_nonneg D
    have := D.hLp; have := D.hLbd; have := D.hpmin
    have h1 : 0 ≤ D.Lp / D.pmin * |Bnorm + 1 - a₁| := by positivity
    have h2 : 0 ≤ (D.Lbd + D.Lp / D.pmin * D.bbar + D.Lp / D.pmin * D.pbar * Real.exp 1 * D.W +
      1) * T := by have := hT.le; positivity
    simp only [hL', ConstSetup.Lc]; linarith
  -- Per-sample facts on the good sets.
  have hkey : ∀ k, ∀ ω ∈ Gd k,
      Package.Setup (k + 2) (m k) b d p G D.bbar D.dbar D.pbar D.pmin D.Lp D.Lbd a a₁ M L'
        (θ k) CR (Bnorm + 1) A (T * Real.log ((k + 2 : ℕ) : ℝ)) (y k) ∧
      spacing (m k) * Real.log ((k + 2 : ℕ) : ℝ) ≤ 1 ∧
      1 ≤ D.bmin * ((k + 2 : ℕ) : ℝ) ^ a ∧
      ∃ N, PathFacts.GoodPath (k + 2) (m k) b d p G a M L' (θ k) T (n₀ k ω) (ξ k ω) N ∧
        ∀ u ∈ Icc 0 T, ∀ i, |PathFacts.Ahat (k + 2) (m k) b d p G a (n₀ k ω) (ξ k ω) N (i + 1) u -
          PathFacts.Ahat (k + 2) (m k) b d p G a (n₀ k ω) (ξ k ω) N i u| ≤
          spacing (m k) * Omega.Dg (k + 2) (m k) G D.bbar D.dbar D.pbar D.pmin D.Lp D.Lbd a a₁
            (θ k) CR (Bnorm + 1) A T := by
    intro k ω hω
    obtain ⟨hk1, hsz, hlip, hr, hng, hnb⟩ := hω
    have hk := hk₁ k hk1
    obtain ⟨S, hh1, hKb⟩ := hk₀ k hk.1
    have hx0 := NoiseGood.path_zero hng (n₀ k ω)
    have hB0 : ∀ i, exponent (k + 2) (n₀ k ω i) ≤ Bnorm + 1 := by
      intro i
      have h1 : B k ω 0 (trait (m k) i) = exponent (k + 2) (n₀ k ω i) := by
        rw [hB_eq, Interp2.interpolate_trait]
        simp only [BFacts.β, zero_mul, hx0]
      have h2 := ContinuousMap.dist_apply_le_dist (f := B k ω 0) (g := β₀) (trait (m k) i)
      have h3 : |β₀ (trait (m k) i)| ≤ Bnorm := β₀.norm_coe_le_norm _
      rw [h1, Real.dist_eq] at h2
      have := (abs_le.1 h3).2
      have := (abs_le.1 (h2.trans hr.le)).2
      linarith [hk.2]
    have I := ControlHelp.init_of (K := k + 2) (by omega) S.h2 (ta_lt ha ha1).le hBM hAL hA.le
      hsz hlip hB0
    obtain ⟨N, hP, hgrad⟩ := Omega.facts S I (NoiseGood.noiseOK hng _) hnb hT.le
    exact ⟨S, hh1, hKb, N, hP, hgrad⟩
  have hθ0 : Tendsto θ atTop (𝓝 0) := by
    have hδpos : ∀ k, 0 < spacing (m k) := fun k => by unfold spacing; positivity
    have := (tendsto_δ hδpos hδc').mul (tendsto_rpow_neg_KK (te_pos ha ha1))
    rw [zero_mul] at this; exact this
  have hCq : ∀ k, spacing (m k) * Real.log ((k + 2 : ℕ) : ℝ) ≤ 1 →
      ∀ n : Population (m k), Good.GoodState (k + 2) (m k) a M L' n → ∀ i,
        |LogCount.Lf (k + 2) (m k) b d p G n i| ≤ Cq := by
    intro k hh1 n hn i
    have hpos : 0 < spacing (m k) * Real.log ((k + 2 : ℕ) : ℝ) :=
      mul_pos (by unfold spacing; positivity) (Real.log_pos (by norm_cast; omega))
    exact BFacts.abs_Lf_le_good (by omega) D.hb D.hd D.hp D.hG0 D.hbb D.hdb D.hpb
      (hCR _ hpos hh1) hn i
  refine ⟨Gd, max L' Cq, max |a| |M|, fun k => max (r₀ k) (2 * θ k),
    le_max_of_le_left hL'0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `r → 0`
    have := hr₀.max (hθ0.const_mul 2)
    rwa [mul_zero, max_self] at this
  · -- `P (Gd k)ᶜ → 0`
    sorry
  · -- bound
    intro k ω hω t ht x
    obtain ⟨-, -, -, N, hP, -⟩ := hkey k ω hω
    rw [hB_eq]; exact BFacts.bound hP ht x
  · -- Lipschitz in the trait
    intro k ω hω t ht x z
    obtain ⟨-, -, -, N, hP, -⟩ := hkey k ω hω
    rw [hB_eq, hB_eq]
    exact (BFacts.lip hP hL'0 ht x z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · -- time modulus
    intro k ω hω s hs t ht x
    obtain ⟨-, hh1, -, N, hP, -⟩ := hkey k ω hω
    rw [hB_eq, hB_eq]
    refine (BFacts.time_modulus hP (hCq k hh1) ht hs x).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      (le_max_right _ _)
  · -- initial values
    intro k ω hω x
    obtain ⟨-, -, -, hr, -, -⟩ := hω
    have h2 := ContinuousMap.dist_apply_le_dist (f := B k ω 0) (g := β₀) x
    rw [Real.dist_eq] at h2
    exact (h2.trans hr.le).trans (le_max_left _ _)
  · -- identification
    sorry

end Control

end WantedExt.Biology.HamiltonJacobiLimitWanted
