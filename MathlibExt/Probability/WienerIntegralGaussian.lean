/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ItoIntegral
public import MathlibExt.Probability.Distributions.GaussianL2Limit
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.NormNum

/-! # Gaussian laws for deterministic Wiener integrals on a finite horizon -/

namespace MathlibExt.Probability.WienerIntegralGaussianWanted

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal ProbabilityTheory

noncomputable section

private abbrev timeLaw (T : ℝ≥0) : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
private def det {Ω : Type*} (g : ℝ → ℝ) (u : ℝ≥0) (_ : Ω) := g u
private def grid (T : ℝ≥0) (n : ℕ) (k : Fin (n + 1)) := T * k.val / n
private def step (T : ℝ≥0) (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :=
  ∑ k : Fin n, (Ioc (grid T n k.castSucc) (grid T n k.succ)).indicator
    (fun _ ↦ g (grid T n k.castSucc)) x.toNNReal
private lemma step_meas (T : ℝ≥0) (n : ℕ) (g : ℝ → ℝ) : Measurable (step T n g) :=
  Finset.measurable_sum _ fun _ _ ↦
    (measurable_const.indicator measurableSet_Ioc).comp measurable_real_toNNReal
private lemma step_mem (T : ℝ≥0) (n : ℕ) (g : ℝ → ℝ) : MemLp (step T n g) 2 (timeLaw T) := by
  refine MemLp.of_bound (step_meas T n g).aestronglyMeasurable
    (∑ k : Fin n, |g (grid T n k.castSucc)|) (Eventually.of_forall ?_)
  intro u; rw [Real.norm_eq_abs]; apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum; intro k _
  by_cases h : u.toNNReal ∈ Ioc (grid T n k.castSucc) (grid T n k.succ) <;> simp [h]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
private abbrev Riem (F : Filtration ℝ≥0 mΩ) (g : ℝ → ℝ) (T : ℝ≥0) (n : ℕ) :=
  ElementaryIntegrand.riemann F g T n
private lemma process_step (g : ℝ → ℝ) (n : ℕ) (u : ℝ) (ω : Ω) :
    (Riem F g T n).toProcess u.toNNReal ω = step T n g u := rfl
private lemma det_meas {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun p : ℝ × Ω ↦ restrictIoc (det f) T p.1.toNNReal p.2 :=
  measurable_restrictIoc
    ((hf.comp (NNReal.continuous_coe.measurable.comp measurable_real_toNNReal)).comp
      measurable_fst) _

private lemma dist_step [IsProbabilityMeasure P] (n : ℕ) (g f : ℝ → ℝ) (hf : Measurable f) :
    integrandDist P (Riem F g T n).toProcess (det f) T =
      eLpNorm (step T n g - f) 2 (timeLaw T) ^ 2 := by
  have e := eLpNorm_nnreal_pow_eq_lintegral (μ := timeLaw T) (p := (2 : ℝ≥0)) (by norm_num)
    ((step_meas T n g).sub hf).aestronglyMeasurable
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at e
  rw [e, integrandDist]; simp only [process_step, det]
  have eq : (fun u : ℝ ↦ ‖step T n g u - f u.toNNReal‖ₑ ^ 2) =ᵐ[timeLaw T]
      fun u ↦ ‖(step T n g - f) u‖ₑ ^ 2 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with u hu
    rw [Real.coe_toNNReal _ hu.1.le]; rfl
  rw [lintegral_congr_ae eq]; simp

private lemma continuous_step_limit {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n ↦ eLpNorm (step T n g - g) 2 (timeLaw T)) atTop (𝓝 0) := by
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) := ⊥
  let P := Measure.dirac ()
  have h := tendsto_integrandDist_riemann (F := F) (P := P) hg T
  change Tendsto (fun n ↦ integrandDist P (Riem F g T n).toProcess (det g) T) atTop (𝓝 0) at h
  simp_rw [dist_step _ _ _ hg.measurable] at h
  have h' := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp h
  simpa [Function.comp_def, ← ENNReal.rpow_natCast_mul] using h'

-- Simultaneous approximation uses one grid at each stage, with unrelated coefficients for
-- the individual test functions. This also covers an empty family and a zero-length horizon.
private lemma approximate {k : ℕ} (f : Fin k → ℝ → ℝ)
    (hf : ∀ i, MemLp (f i) 2 (timeLaw T)) :
    ∃ (N : ℕ → ℕ) (g : ℕ → Fin k → ℝ → ℝ), ∀ i,
      Tendsto (fun n ↦ eLpNorm (step T (N n) (g n i) - f i) 2 (timeLaw T)) atTop (𝓝 0) := by
  let d (n : ℕ) := (1 / 2 : ℝ≥0∞) ^ n
  have dpos (n : ℕ) : 0 < d n := ENNReal.pow_pos (by norm_num) _
  have dlim : Tendsto d atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  choose g hg using fun n i ↦
    MemLp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (hf i) (dpos n).ne'
  have allN (n : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ i,
      eLpNorm (step T m (g n i) - g n i) 2 (timeLaw T) ≤ d n := by
    apply eventually_all.mpr; intro i; exact ENNReal.tendsto_nhds_zero.mp
      (continuous_step_limit (T := T) (hg n i).2.2.1) _ (dpos n)
  choose N hN using fun n ↦ (allN n).exists
  refine ⟨N, g, fun i ↦ ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n ↦ d n + d n) atTop (𝓝 0) by simpa using dlim.add dlim)
    (fun _ ↦ zero_le)
  intro n; calc
    _ = eLpNorm ((step T (N n) (g n i) - g n i) + (g n i - f i)) 2 (timeLaw T) := by
      rw [sub_add_sub_cancel]
    _ ≤ _ := (eLpNorm_add_le (by norm_num)).trans (add_le_add (hN n i) (by
      rw [eLpNorm_sub_comm]; exact (hg n i).2.1))

private abbrev AdaptOn (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :=
  ∀ t ≤ T, Measurable[F t] (B t)
private abbrev IndepOn (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :=
  ∀ s t, s ≤ t → t ≤ T → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P
private def inc (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) {n : ℕ} (i : Fin n) (ω : Ω) :=
  B (grid T n i.succ) ω - B (grid T n i.castSucc) ω
private lemma grid_le (T : ℝ≥0) (n : ℕ) (k : Fin (n + 1)) : grid T n k ≤ T :=
  ElementaryIntegrand.mul_natCast_div_le_self (Nat.le_of_lt_succ k.isLt)
private lemma grid_mono (T : ℝ≥0) (n : ℕ) : Monotone (grid T n) := by
  intro i j hij; have h : (i.val : ℝ≥0) ≤ j.val := by exact_mod_cast hij
  dsimp [grid]; gcongr

-- Peel off the last increment: every earlier rectangle event belongs to its left-end
-- sigma-algebra. No independence beyond T is required.
private lemma independent_grid [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (had : AdaptOn F B T) (hi : IndepOn P F B T) (n : ℕ) : iIndepFun (inc B T (n := n)) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert k s hlt ih =>
    intro hs
    have hK := hs k (Finset.mem_insert_self ..)
    have hS i (h : i ∈ s) := hs i (Finset.mem_insert_of_mem h)
    have hkm : MeasurableSet[MeasurableSpace.comap (inc B T k) inferInstance]
        (inc B T k ⁻¹' sets k) :=
      hK.preimage (comap_measurable ..)
    have hist : MeasurableSet[F (grid T n k.castSucc)] (⋂ i ∈ s, inc B T i ⁻¹' sets i) := by
      refine MeasurableSet.biInter s.countable_toSet fun i h ↦ ?_
      have h₁ := grid_mono T n (Fin.succ_le_castSucc_iff.mpr (hlt i h))
      have h₂ := grid_mono T n (Fin.castSucc_le_succ i)
      exact (hS i h).preimage (((had _ (grid_le ..)).mono (F.mono h₁) le_rfl).sub
        ((had _ (grid_le ..)).mono (F.mono (h₂.trans h₁)) le_rfl))
    have H := (Indep_iff _ _ P).mp (hi _ _ (grid_mono T n (Fin.castSucc_le_succ k)) (grid_le ..))
    rw [Finset.set_biInter_insert, Finset.prod_insert (fun h ↦ (hlt k h).false), ← ih hS]
    exact H _ _ hkm hist

private lemma step_value (g : ℝ → ℝ) (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (Riem F g T n).itoIntegral B T ω = ∑ k : Fin n, g (grid T n k.castSucc) * inc B T k ω := by
  simp only [ElementaryIntegrand.itoIntegral, Riem, ElementaryIntegrand.riemann, inc, grid,
    min_eq_left (ElementaryIntegrand.mul_natCast_div_le_self (Nat.le_of_lt_succ (Fin.isLt _)))]
  rfl

private lemma gaussian_grid {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianRealOn B P T)
    (had : AdaptOn F B T) (hi : IndepOn P F B T) {k : ℕ} (g : Fin k → ℝ → ℝ) (n : ℕ) :
    HasGaussianLaw (fun ω i ↦ (Riem F (g i) T n).itoIntegral B T ω) P := by
  have := (hB.2 0 T zero_le le_rfl).isProbabilityMeasure
  have h := (independent_grid had hi n).hasGaussianLaw (fun i ↦
    (hB.2 _ _ (grid_mono T n (Fin.castSucc_le_succ i)) (grid_le ..)).hasGaussianLaw)
  let A : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin n, g i (grid T n j.castSucc) • ContinuousLinearMap.proj j
  convert h.map A using 1
  funext ω i; simp [A, step_value, inc]

private lemma mean_grid {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianRealOn B P T) (g : ℝ → ℝ) (n : ℕ) :
    ∫ ω, (Riem F g T n).itoIntegral B T ω ∂P = 0 := by
  have law (i : Fin n) : HasLaw (inc B T i)
      (gaussianReal 0 (grid T n i.succ - grid T n i.castSucc)) P :=
    hB.2 _ _ (grid_mono T n (Fin.castSucc_le_succ i)) (grid_le ..)
  simp_rw [step_value]
  rw [integral_finsetSum _ (fun i _ ↦ (law i).hasGaussianLaw.integrable.const_mul _)]
  simp only [integral_const_mul, fun i ↦ (law i).integral_eq.trans integral_id_gaussianReal,
    mul_zero, Finset.sum_const_zero]

private lemma value_mem {B : ℝ≥0 → Ω → ℝ} (f : ℝ → ℝ) : MemLp (itoIntegral P F B (det f) T) 2 P :=
  (Lp.memLp _).ae_eq (itoIntegral_ae_eq P F B (det f) T).symm

private lemma approximates {f : ℝ → ℝ} (hf : Measurable f) {N : ℕ → ℕ} {g : ℕ → ℝ → ℝ}
    [IsProbabilityMeasure P]
    (h : Tendsto (fun n ↦ eLpNorm (step T (N n) (g n) - f) 2 (timeLaw T)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ integrandDist P (Riem F (g n) T (N n)).toProcess (det f) T) atTop (𝓝 0) := by
  simp_rw [dist_step _ _ _ hf]
  simpa [Function.comp_def] using
    (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp h

private lemma value_limit {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianRealOn B P T)
    (had : AdaptOn F B T) (hi : IndepOn P F B T) {f : ℝ → ℝ} (hf : Measurable f)
    {N : ℕ → ℕ} {g : ℕ → ℝ → ℝ}
    (h : Tendsto (fun n ↦ eLpNorm (step T (N n) (g n) - f) 2 (timeLaw T)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((Riem F (g n) T (N n)).itoIntegral B T -
        itoIntegral P F B (det f) T) 2 P)
      atTop (𝓝 0) := by
  have := (hB.2 0 T zero_le le_rfl).isProbabilityMeasure
  let A n := Riem F (g n) T (N n)
  have hL := tendsto_toL2_itoIntegral_on hB had hi (det_meas hf) (approximates hf h)
  have e := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hL
  apply e.congr; intro n; apply eLpNorm_congr_ae
  have hm : MemLp ((A n).itoIntegral B T) 2 P := by
    have := (gaussian_grid hB had hi (k := 1) (fun _ ↦ g n) (N n)).map
      (ContinuousLinearMap.proj (0 : Fin 1))
    exact this.memLp_two
  have eq : (toL2 P ((A n).itoIntegral B T) : Ω → ℝ) =ᵐ[P] (A n).itoIntegral B T := by
    rw [toL2, dite_eq_left hm]; exact hm.coeFn_toLp
  exact eq.sub (itoIntegral_ae_eq P F B (det f) T).symm

private abbrev Ival (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (f : ℝ → ℝ) (T : ℝ≥0) :=
  itoIntegral P F B (det f) T

private lemma joint_limit {k : ℕ} {X : ℕ → Fin k → Ω → ℝ} {Y : Fin k → Ω → ℝ}
    (hX : ∀ n, HasGaussianLaw (fun ω i ↦ X n i ω) P) (hY : ∀ i, AEStronglyMeasurable (Y i) P)
    (hl : ∀ i, Tendsto (fun n ↦ eLpNorm (X n i - Y i) 2 P) atTop (𝓝 0)) :
    HasGaussianLaw (fun ω i ↦ Y i ω) P := by
  classical
  have gp (n : ℕ) : IsGaussianProcess (X n) P :=
    ⟨fun s ↦ (hX n).map (ContinuousLinearMap.pi (fun i : s ↦ ContinuousLinearMap.proj i.val))⟩
  have h := (IsGaussianProcess.of_tendsto_eLpNorm gp hY hl).hasGaussianLaw Finset.univ
  exact h.map (ContinuousLinearMap.pi fun i : Fin k ↦
    ContinuousLinearMap.proj (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset (Fin k))))

private lemma finite_family {k : ℕ} {B : ℝ≥0 → Ω → ℝ} (f : Fin k → ℝ → ℝ)
    (hB : IsPreBrownianRealOn B P T) (had : AdaptOn F B T) (hi : IndepOn P F B T)
    (hf : ∀ i, Measurable (f i)) (hm : ∀ i, MemLp (f i) 2 (timeLaw T)) :
    (∀ i, IsItoApproximable P F (det (f i)) T) ∧
    HasGaussianLaw (fun ω i ↦ Ival P F B (f i) T ω) P ∧
    (∀ i, ∫ ω, Ival P F B (f i) T ω ∂P = 0) ∧
    (∀ i j, cov[Ival P F B (f i) T, Ival P F B (f j) T; P] = ∫ t, f i t * f j t ∂timeLaw T) ∧
    (∀ i, HasLaw (Ival P F B (f i) T)
      (gaussianReal 0 (∫ t, (f i t) ^ 2 ∂timeLaw T).toNNReal) P) := by
  classical
  have := (hB.2 0 T zero_le le_rfl).isProbabilityMeasure
  obtain ⟨N, g, h⟩ := approximate f hm
  let A (n : ℕ) (i : Fin k) := Riem F (g n i) T (N n)
  let X n i := (A n i).itoIntegral B T
  let Y i := Ival P F B (f i) T
  have G (n : ℕ) : HasGaussianLaw (fun ω i ↦ X n i ω) P := gaussian_grid hB had hi _ _
  have G' (n : ℕ) (i : Fin k) : HasGaussianLaw (X n i) P := (G n).map (ContinuousLinearMap.proj i)
  have hY i : MemLp (Y i) 2 P := value_mem _
  have lim (i : Fin k) : Tendsto (fun n ↦ eLpNorm (X n i - Y i) 2 P) atTop (𝓝 0) :=
    value_limit hB had hi (hf i) (h i)
  have joint := joint_limit G (fun i ↦ (hY i).aestronglyMeasurable) lim
  have mean i : ∫ ω, Y i ω ∂P = 0 := by
    have L := tendsto_integral_of_L1' (Y i) (Eventually.of_forall (fun n ↦ (G' n i).integrable))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (lim i) (fun _ ↦ zero_le)
        (fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)))
    have zero (n : ℕ) : ∫ ω, X n i ω ∂P = 0 := mean_grid hB _ _
    simp_rw [zero] at L; exact tendsto_nhds_unique L tendsto_const_nhds
  have cov (i j : Fin k) : cov[Y i, Y j; P] = ∫ t, f i t * f j t ∂timeLaw T := by
    have left := tendsto_integral_mul_of_tendsto_eLpNorm (fun n ↦ (G' n i).memLp_two)
      (fun n ↦ (G' n j).memLp_two) (hY i) (hY j) (lim i) (lim j)
    have right := tendsto_integral_mul_of_tendsto_eLpNorm (fun n ↦ step_mem T (N n) (g n i))
      (fun n ↦ step_mem T (N n) (g n j)) (hm i) (hm j) (h i) (h j)
    have eq (n : ℕ) : (∫ ω, X n i ω * X n j ω ∂P) =
        ∫ u, step T (N n) (g n i) u * step T (N n) (g n j) u ∂timeLaw T := by
      have pr := (A n i).integral_itoIntegral_mul_on (A n j) hB had hi
      simpa only [A, process_step, intervalIntegral.integral_of_le T.coe_nonneg, integral_const,
        probReal_univ, one_smul] using pr
    rw [covariance_eq_sub (hY i) (hY j), mean, mean, mul_zero, sub_zero]
    exact tendsto_nhds_unique left (right.congr (fun n ↦ (eq n).symm))
  refine ⟨fun i ↦ ⟨det_meas (hf i), fun n ↦ A n i, approximates (hf i) (h i)⟩, joint, mean, cov, ?_⟩
  intro i; have Gi : HasGaussianLaw (Y i) P := joint.map (ContinuousLinearMap.proj i)
  refine ⟨Gi.aemeasurable, ?_⟩
  rw [Gi.map_eq_gaussianReal, mean, ← covariance_self Gi.aemeasurable, cov]; simp only [sq]

-- Take an almost-surely convergent subsequence. Its limsup is an explicitly measurable
-- functional on the coordinate path space, so the choice of Itô representative cannot
-- introduce dependence on randomness outside the stopped driver.
private lemma path_function {B : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} (hB : IsPreBrownianRealOn B P T)
    (had : AdaptOn F B T) (hi : IndepOn P F B T) (hf : Measurable f) (hm : MemLp f 2 (timeLaw T)) :
    ∃ C : (ℝ≥0 → ℝ) → ℝ, Measurable C ∧
      (fun ω ↦ C (fun t ↦ B (min t T) ω)) =ᵐ[P] Ival P F B f T := by
  have := (hB.2 0 T zero_le le_rfl).isProbabilityMeasure
  obtain ⟨N, g, h⟩ := approximate (k := 1) (fun _ ↦ f) (fun _ ↦ hm)
  have hl := value_limit hB had hi hf (h 0)
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hl).exists_seq_tendsto_ae
  let sum (n : ℕ) (b : ℝ≥0 → ℝ) := ∑ k : Fin (N n), g n 0 (grid T (N n) k.castSucc) *
    (b (grid T (N n) k.succ) - b (grid T (N n) k.castSucc))
  refine ⟨fun b ↦ limsup (fun n ↦ sum (s n) b) atTop,
    Measurable.limsup (fun _ ↦ by dsimp [sum]; fun_prop), ?_⟩
  filter_upwards [hs] with ω hω
  apply Tendsto.limsup_eq
  simpa only [sum, step_value, inc, min_eq_left (grid_le ..)] using hω

private lemma integrals_ae_eq {B : ℝ≥0 → Ω → ℝ} {a b : ℝ → ℝ} (hB : IsPreBrownianRealOn B P T)
    (had : AdaptOn F B T) (hi : IndepOn P F B T) (ha : Measurable a) (hb : Measurable b)
    (hm : MemLp a 2 (timeLaw T)) (hab : a =ᵐ[timeLaw T] b) :
    IsItoApproximable P F (det b) T ∧ Ival P F B a T =ᵐ[P] Ival P F B b T := by
  have := (hB.2 0 T zero_le le_rfl).isProbabilityMeasure
  obtain ⟨N, g, h⟩ := approximate (k := 1) (fun _ ↦ a) (fun _ ↦ hm)
  have h' : Tendsto (fun n ↦ eLpNorm (step T (N n) (g n 0) - b) 2 (timeLaw T)) atTop (𝓝 0) :=
    (h 0).congr fun _ ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub hab)
  have L₁ := tendsto_toL2_itoIntegral_on hB had hi (det_meas ha) (approximates ha (h 0))
  have L₂ := tendsto_toL2_itoIntegral_on hB had hi (det_meas hb) (approximates hb h')
  refine ⟨⟨det_meas hb, _, approximates hb h'⟩, ?_⟩
  exact (itoIntegral_ae_eq P F B (det a) T).trans ((tendsto_nhds_unique L₁ L₂) ▸
    (itoIntegral_ae_eq P F B (det b) T).symm)

/-- **Wiener integrals of deterministic integrands are Gaussian.** Let `B` be pre-Brownian on
`[0, T]`, adapted to `F` through `T` with increments independent of the past through `T`, and
`fᵢ ∈ L²(0, T)` deterministic and measurable. Then each `fᵢ` is Itô-approximable, the vector of
Itô integrals is centered Gaussian with covariance `∫ fᵢ fⱼ`, and each integral has law
`N(0, ∫ f²)`. For motions `Wʲ` pre-Brownian on `[0, T]` with the same filtration hypotheses,
independent through `T`, and deterministic measurable `gⱼ ∈ L²(0, T)`, the integrals `∫ gⱼ dWʲ`
are independent with laws `N(0, ∫ gⱼ²)`. They are identically distributed when the same
integrand is used for every driver; being constant in time separately does not suffice.
Measurable integrands equal almost everywhere on `(0,T]` give almost surely equal integrals.

Source: J. van Neerven, *Stochastic Evolution Equations*,
[Lecture 6, “Stochastic integration I: the Wiener integral”](https://ocw.tudelft.nl/wp-content/uploads/Lecture06.pdf)
(2010). Definition 6.5 and its discussion (p. 75) give the Gaussian covariance rule;
Example 6.12 (p. 77) uses independent Brownian coordinates. Theorem 6.14 and Definition 6.15,
with (6.2) and the scalar specialization (pp. 78–80), give the step-function isometry and its
extension to square-integrable deterministic integrands. -/
public theorem wiener_integral_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {T : ℝ≥0} :
    (∀ (k : ℕ) (B : ℝ≥0 → Ω → ℝ) (f : Fin k → ℝ → ℝ)
      (hB : IsPreBrownianRealOn B P T)
      (hBF : ∀ t : ℝ≥0, t ≤ T → Measurable[F t] (B t))
      (hBInd : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
        Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
      (hf_meas : ∀ i, Measurable (f i))
      (hf_mem : ∀ i, MemLp (f i) 2 (volume.restrict (Set.Ioc (0:ℝ) T))),
      (∀ i, IsItoApproximable P F (fun u _ ↦ f i u) T) ∧
      HasGaussianLaw (fun ω i ↦ itoIntegral P F B (fun u _ ↦ f i u) T ω) P ∧
      (∀ i, ∫ ω, itoIntegral P F B (fun u _ ↦ f i u) T ω ∂P = 0) ∧
      (∀ i j, cov[itoIntegral P F B (fun u _ ↦ f i u) T,
        itoIntegral P F B (fun u _ ↦ f j u) T; P] =
        ∫ t in Set.Ioc (0:ℝ) T, f i t * f j t ∂volume) ∧
      (∀ i, HasLaw (itoIntegral P F B (fun u _ ↦ f i u) T)
        (gaussianReal 0 (∫ t in Set.Ioc (0:ℝ) T, (f i t)^2 ∂volume).toNNReal) P))
    ∧
    (∀ (W : ℕ → ℝ≥0 → Ω → ℝ) (g : ℕ → ℝ → ℝ)
      (hW : ∀ j, IsPreBrownianRealOn (W j) P T)
      (hWF : ∀ (j : ℕ) (t : ℝ≥0), t ≤ T → Measurable[F t] (W j t))
      (hWInd : ∀ (j : ℕ) (s t : ℝ≥0), s ≤ t → t ≤ T →
        Indep (MeasurableSpace.comap (fun ω ↦ W j t ω - W j s ω) inferInstance) (F s) P)
      (hWindep : iIndepFun (fun j ω t ↦ W j (min t T) ω) P)
      (hg_meas : ∀ j, Measurable (g j))
      (hg_mem : ∀ j, MemLp (g j) 2 (volume.restrict (Set.Ioc (0:ℝ) T))),
      (∀ j, IsItoApproximable P F (fun u _ ↦ g j u) T) ∧
      iIndepFun (fun j ω ↦ itoIntegral P F (W j) (fun u _ ↦ g j u) T ω) P ∧
      (∀ j, HasLaw (itoIntegral P F (W j) (fun u _ ↦ g j u) T)
        (gaussianReal 0 (∫ t in Set.Ioc (0:ℝ) T, (g j t)^2 ∂volume).toNNReal) P))
    ∧
    (∀ (B : ℝ≥0 → Ω → ℝ) (a b : ℝ → ℝ)
      (_hB : IsPreBrownianRealOn B P T)
      (_hBF : ∀ t : ℝ≥0, t ≤ T → Measurable[F t] (B t))
      (_hBInd : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
        Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
      (_ha_meas : Measurable a) (_hb_meas : Measurable b)
      (_ha_mem : MemLp a 2 (volume.restrict (Set.Ioc (0:ℝ) T)))
      (_hab : a =ᵐ[volume.restrict (Set.Ioc (0:ℝ) T)] b),
      IsItoApproximable P F (fun u _ ↦ b u) T ∧
      itoIntegral P F B (fun u _ ↦ a u) T =ᵐ[P]
        itoIntegral P F B (fun u _ ↦ b u) T) := by
  refine ⟨fun _ _ f hB had hi hf hm ↦ finite_family f hB had hi hf hm, ?_,
    fun _ _ _ hB had hi ha hb hm hab ↦ integrals_ae_eq hB had hi ha hb hm hab⟩
  intro W g hW had hi independent hg hm
  have one j := finite_family (k := 1) (fun _ ↦ g j) (hW j) (had j) (hi j)
    (fun _ ↦ hg j) (fun _ ↦ hm j)
  choose C hC heq using fun j ↦ path_function (hW j) (had j) (hi j) (hg j) (hm j)
  exact ⟨fun j ↦ (one j).1 0, iIndepFun.congr heq (independent.comp C hC),
    fun j ↦ (one j).2.2.2.2 0⟩

end
end MathlibExt.Probability.WienerIntegralGaussianWanted
