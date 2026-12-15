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
    set C := D.bbar + D.dbar + D.pbar * CR with hCdef
    set C₁ := 8 * C + 16 * C ^ 2 / D.bmin with hC₁
    set c₀ := ControlHelp.c₀
    set t1 : ℕ → ℝ := fun k => (1 / spacing (m k)) * (4 * ((C₁ / KK k ^ ta a₁ a₂) *
      (T * Real.log (KK k) + 1)) / (c₀ * (Real.log (KK k) *
        (spacing (m k) * KK k ^ (-te a₁ a₂)) / 2) ^ 2)) with ht1
    set t2 : ℕ → ℝ := fun k => Real.exp (-((M + 2 + a2p a₂ / 4) * Real.log (KK k))) *
      ((1 + (1 / spacing (m k)) * (KK k ^ M * C)) * (T * Real.log (KK k) + 1)) / c₀ with ht2
    have hδpos : ∀ k, 0 < spacing (m k) := fun k => by unfold spacing; positivity
    have hC0 : 0 ≤ C := by
      have := ConstSetup.bbar_nonneg D; have := ConstSetup.dbar_nonneg D
      have := ConstSetup.pbar_nonneg D
      have hCR0 : 0 ≤ CR := by have := hCR 1 one_pos le_rfl ∅; simpa using this
      positivity
    have hT1 := BadRate.tendsto_term1 ha ha1 hδpos hs C₁ c₀ T
    have hT2 := BadRate.tendsto_term2 (M := M) (C := C) (c₀ := c₀)
      (ConstSetup.Mc_nonneg D hT.le (norm_nonneg _)) hC0 ControlHelp.c₀_pos hT.le hδpos hs
    have hbound : Tendsto (fun k => P {ω | ∃ i j : Fin ((m k : ℕ+) : ℕ), i ≠ j ∧
        A < |exponent (k + 2) (n₀ k ω i) - exponent (k + 2) (n₀ k ω j)| /
          dist (trait (m k) i) (trait (m k) j)} + P {ω | r₀ k ≤ dist (B k ω 0) β₀} +
        ENNReal.ofReal (t1 k) + ENNReal.ofReal (t2 k)) atTop (𝓝 0) := by
      have := ((hdl.add hPr₀).add (ENNReal.tendsto_ofReal hT1)).add (ENNReal.tendsto_ofReal hT2)
      simp only [add_zero, ENNReal.ofReal_zero] at this
      exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun k => by simp) ?_
    filter_upwards [eventually_ge_atTop k₁] with k hk
    obtain ⟨S, hh1, hKb⟩ := hk₀ k (hk₁ k hk).1
    have hpos : 0 < spacing (m k) * Real.log ((k + 2 : ℕ) : ℝ) :=
      mul_pos (hδpos k) (Real.log_pos (by norm_cast; omega))
    have hRin := hCR _ hpos hh1
    have hS0 : P {ω | ¬ ∀ i, KK k ^ a₁ ≤ (n₀ k ω i : ℝ)} = 0 := by
      have := hsize k; rw [ae_iff] at this; exact this
    have hS3 : P {ω | ξ k ω ∈ (NoiseGood.NG (k + 2) (m k) b d p G)ᶜ} = 0 := by
      have h := IndepBound.measure_mem_le P (hinitialMeasurable k) (hnoise k) (hindependent k)
        (fun _ => (NoiseGood.NG (k + 2) (m k) b d p G)ᶜ) (ε := 0) (fun _ => by
          have := NoiseGood.ae_NG (m := m k) (k + 2) b d p G
          rw [ae_iff] at this; exact le_of_eq this)
      exact nonpos_iff_eq_zero.1 h
    have hS4 : P {ω | ξ k ω ∈ GoodEvent.bad (k + 2) (m k) b d p G a M L'
        (T * Real.log (KK k)) (θ k) (y k) (n₀ k ω)} ≤
        ENNReal.ofReal (t1 k) + ENNReal.ofReal (t2 k) := by
      refine IndepBound.measure_mem_le P (hinitialMeasurable k) (hnoise k) (hindependent k)
        (fun x => GoodEvent.bad (k + 2) (m k) b d p G a M L' (T * Real.log (KK k)) (θ k) (y k) x)
        (fun x => ?_)
      refine (GoodEvent.measure_bad_le (a := a) (M := M) (L' := L') (by omega) D.hb D.hd D.hp
        D.hG0 D.hbb D.hdb D.hpb D.hbmin0 D.hbmin hKb hC0 hRin S.ht S.hθ S.hy x).trans
        (le_of_eq ?_)
      rw [ControlHelp.clockMean_eq, ← show c₀ = ControlHelp.c₀ from rfl]
      congr 2
      · simp only [t1, θ, ConstSetup.θc, C₁, C, KK, ← ha_def]
        have hKa : 0 < KK k ^ ta a₁ a₂ := Real.rpow_pos_of_pos (KK_pos k) _
        have hm : (0 : ℝ) < (m k : ℝ) := by exact_mod_cast (m k).pos
        have hb0 := D.hbmin0
        unfold spacing
        field_simp
      · simp only [t2, y, ConstSetup.yc, KK, ← hM, C]
        have hm : (0 : ℝ) < (m k : ℝ) := by exact_mod_cast (m k).pos
        unfold spacing
        field_simp
    have hS1 : {ω | ¬ ∀ i j, i ≠ j → |exponent (k + 2) (n₀ k ω i) - exponent (k + 2) (n₀ k ω j)| ≤
        A * dist (trait (m k) i) (trait (m k) j)} ⊆ {ω | ∃ i j : Fin ((m k : ℕ+) : ℕ), i ≠ j ∧
        A < |exponent (k + 2) (n₀ k ω i) - exponent (k + 2) (n₀ k ω j)| /
          dist (trait (m k) i) (trait (m k) j)} := by
      intro ω hω
      simp only [mem_ofPred_eq, not_forall, not_le] at hω ⊢
      obtain ⟨i, j, hij, h⟩ := hω
      have hd : 0 < dist (trait (m k) i) (trait (m k) j) :=
        dist_pos.2 fun h' => hij (Grid.trait_injective _ h')
      exact ⟨i, j, hij, (lt_div_iff₀ hd).2 h⟩
    have hsub : (Gd k)ᶜ ⊆ {ω | ¬ ∀ i, KK k ^ a₁ ≤ (n₀ k ω i : ℝ)} ∪
        {ω | ∃ i j : Fin ((m k : ℕ+) : ℕ), i ≠ j ∧
          A < |exponent (k + 2) (n₀ k ω i) - exponent (k + 2) (n₀ k ω j)| /
            dist (trait (m k) i) (trait (m k) j)} ∪ {ω | r₀ k ≤ dist (B k ω 0) β₀} ∪
        {ω | ξ k ω ∈ (NoiseGood.NG (k + 2) (m k) b d p G)ᶜ} ∪
        {ω | ξ k ω ∈ GoodEvent.bad (k + 2) (m k) b d p G a M L'
          (T * Real.log (KK k)) (θ k) (y k) (n₀ k ω)} := by
      intro ω hω
      by_contra hc
      simp only [mem_union, not_or] at hc
      obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hc
      apply hω
      refine ⟨hk, not_not.1 h0, ?_, not_le.1 h2, not_not.1 h3, h4⟩
      by_contra h5
      exact h1 (hS1 h5)
    calc P (Gd k)ᶜ ≤ P ({ω | ¬ ∀ i, KK k ^ a₁ ≤ (n₀ k ω i : ℝ)} ∪
        {ω | ∃ i j : Fin ((m k : ℕ+) : ℕ), i ≠ j ∧
          A < |exponent (k + 2) (n₀ k ω i) - exponent (k + 2) (n₀ k ω j)| /
            dist (trait (m k) i) (trait (m k) j)} ∪ {ω | r₀ k ≤ dist (B k ω 0) β₀} ∪
        {ω | ξ k ω ∈ (NoiseGood.NG (k + 2) (m k) b d p G)ᶜ} ∪
        {ω | ξ k ω ∈ GoodEvent.bad (k + 2) (m k) b d p G a M L'
          (T * Real.log (KK k)) (θ k) (y k) (n₀ k ω)}) := measure_mono hsub
      _ ≤ _ := by
        refine (measure_union_le _ _).trans ?_
        refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
        refine (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl).trans ?_
        refine (add_le_add (add_le_add (add_le_add
          (measure_union_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
        rw [hS0, hS3, zero_add, add_zero]
        exact (add_le_add le_rfl hS4).trans (le_of_eq (add_assoc _ _ _).symm)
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
    intro ψ hψ ω hω f hf
    have hfacts := fun j => hkey (ψ j) (ω j) (hω j)
    choose hS hh1 hKb N hP hgrad using hfacts
    have hapos : 0 < a := ta_pos ha ha1
    have hψt := hψ.tendsto_atTop
    have hcθk : Tendsto (fun k => Real.log (KK k) * θ k) atTop (𝓝 0) :=
      tendsto_cθ (te_pos ha ha1) hδc'
    have H : ApproxLimit.Hyp T b d p G D.bbar D.dbar D.pbar D.Lp D.Lbd L' D.R₀ L' CR
        (fun j => ψ j + 2) (fun j => m (ψ j))
        (fun j => PathFacts.Ahat (ψ j + 2) (m (ψ j)) b d p G a (n₀ (ψ j) (ω j))
          (ξ (ψ j) (ω j)) (N j))
        (fun j => PathFacts.Yl (ψ j + 2) (m (ψ j)) b d p G (n₀ (ψ j) (ω j)) (ξ (ψ j) (ω j)) (N j))
        (fun j => θ (ψ j)) (fun j => KK (ψ j) ^ a) (fun _ => CR) :=
      { hb := D.hb
        hd := D.hd
        hp := D.hp
        hG0 := D.hG0
        hGc := D.hGc
        hbb := D.hbb
        hdb := D.hdb
        hpb := D.hpb
        hLp := D.hLp
        hLbd := D.hLbd
        hpLip := D.hpLip
        hbdLip := D.hbdLip
        hR₀ := D.hR₀
        hL' := hL'0
        hGr := D.hGr
        hGl := D.hGl
        hint := D.hmom L' hL'0
        hK := fun j => by omega
        hN0 := fun j => Real.rpow_pos_of_pos (KK_pos _) _
        hθ0 := fun j => (hS j).hθ.le
        hCR := fun j => (hS j).hR
        hCRb := fun j => le_rfl
        hder := fun j t ht i => PathFacts.deriv_left (hP j) ⟨ht.1, ht.2.le⟩ i
        hclose := fun j t ht i => PathFacts.Yl_close (hP j) ⟨ht.1, ht.2.le⟩ i
        hgrad := fun j t ht i => by
          refine (hgrad j t ⟨ht.1.le, ht.2.le⟩ i).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by unfold spacing; positivity)
          have hL := (hS j).hL
          have h2 : 0 ≤ 2 * θ (ψ j) / spacing (m (ψ j)) :=
            div_nonneg (by have := (hS j).hθ; linarith) (by unfold spacing; positivity)
          unfold Omega.Dg
          linarith
        hn2 := fun j t ht i => (PathFacts.Yl_good (hP j) ⟨ht.1, ht.2.le⟩).1 i
        hnN := fun j t ht i => by
          have hg := PathFacts.Yl_good (hP j) ⟨ht.1, ht.2.le⟩
          exact Good.rpow_le_of_le_exponent (by omega) (by have := hg.1 i; omega) (hg.2.1 i)
        hLip := fun j t ht i ℓ => (PathFacts.Yl_good (hP j) ⟨ht.1, ht.2.le⟩).2.2.2 i ℓ
        hcθ := hcθk.comp hψt
        hh := hδc'.comp hψt
        hc := tendsto_log_KK.comp hψt
        hN := (tendsto_rpow_KK hapos).comp hψt }
    have hΩsub : {z : ℝ × ℝ | z.1 ∈ Ioo 0 T} ⊆ Icc 0 T ×ˢ univ := fun z hz =>
      ⟨⟨hz.1.le, hz.2.le⟩, mem_univ _⟩
    refine Identify.isViscositySolution_of_hyp H D.hmom
      (fun j i => PathFacts.continuous_Ahat _ _ _ _ _ _ _ _ _ _)
      ((Uniqueness.liftPath_continuousOn f).mono hΩsub) ?_
    intro z r hball ε hε
    have h1 := hf (ε / 2) (half_pos hε)
    have h2 := (tendsto_order.1 (hθ0.comp hψt)).2 (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with j hj1 hj2
    have hj2' : θ (ψ j) < ε / 2 := hj2
    intro w hw
    have hw1 : w.1 ∈ Ioo 0 T := hball hw
    have hlift : liftPath T f w = f ⟨w.1, hw1.1.le, hw1.2.le⟩ (w.2 : Trait) := by
      have hmem : w.1 ∈ Icc (0 : ℝ) T := ⟨hw1.1.le, hw1.2.le⟩
      unfold liftPath; simp only [hmem, ↓reduceDIte]
    have hBf := hj1 ⟨w.1, hw1.1.le, hw1.2.le⟩ (w.2 : Trait)
    rw [hB_eq] at hBf
    have hsB : |ApproxStep.surf (m (ψ j)) (fun i => PathFacts.Ahat (ψ j + 2) (m (ψ j)) b d p G a
        (n₀ (ψ j) (ω j)) (ξ (ψ j) (ω j)) (N j) i) w -
        interpolate (m (ψ j)) (BFacts.β (ψ j + 2) (m (ψ j)) b d p G (n₀ (ψ j) (ω j))
          (ξ (ψ j) (ω j)) w.1) (w.2 : Trait)| ≤ θ (ψ j) := by
      unfold ApproxStep.surf
      refine abs_interpolate_sub_le _ _ (fun i => ?_) _
      have := PathFacts.close_at (hP j) ⟨hw1.1.le, hw1.2.le⟩ i
      rw [abs_sub_comm]; exact this
    rw [hlift]
    calc |ApproxStep.surf (m (ψ j)) (fun i => PathFacts.Ahat (ψ j + 2) (m (ψ j)) b d p G a
          (n₀ (ψ j) (ω j)) (ξ (ψ j) (ω j)) (N j) i) w - f ⟨w.1, hw1.1.le, hw1.2.le⟩ (w.2 : Trait)|
        ≤ |ApproxStep.surf (m (ψ j)) (fun i => PathFacts.Ahat (ψ j + 2) (m (ψ j)) b d p G a
            (n₀ (ψ j) (ω j)) (ξ (ψ j) (ω j)) (N j) i) w -
            interpolate (m (ψ j)) (BFacts.β (ψ j + 2) (m (ψ j)) b d p G (n₀ (ψ j) (ω j))
              (ξ (ψ j) (ω j)) w.1) (w.2 : Trait)| +
          |interpolate (m (ψ j)) (BFacts.β (ψ j + 2) (m (ψ j)) b d p G (n₀ (ψ j) (ω j))
              (ξ (ψ j) (ω j)) w.1) (w.2 : Trait) -
            f ⟨w.1, hw1.1.le, hw1.2.le⟩ (w.2 : Trait)| := abs_sub_le _ _ _
      _ < ε := by linarith

end Control

end WantedExt.Biology.HamiltonJacobiLimitWanted
