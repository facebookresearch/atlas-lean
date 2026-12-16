/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ItoIntegral
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import MathlibExt.Probability.ItoFormula
import MathlibExt.Probability.ItoDensity
import MathlibExt.Probability.BrownianQuadraticVariation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-!
# Integrating a Brownian motion against itself

The trapezoidal sums telescope on every partition. The left sums differ by half the realized
quadratic variation. To identify their limit with `itoIntegral` (defined using *bounded*
elementary integrands), clip the sampled Brownian position and then remove the clipping.
-/

open MeasureTheory Finset Filter Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private noncomputable abbrev sample (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n k : ℕ) := B (T * k / n)

/-- **Left-point self-integral sum.** For any real-valued process $B$, time $T\ge 0$, and
integer $n\ge 1$, set $t_k=kT/n$. The sum is $\sum_{k<n} B_{t_k}(B_{t_{k+1}}-B_{t_k})$.
For $n=0$, the sum is empty and equals zero.

Source: Lawler, *Stochastic Calculus: An Introduction with Applications*,
[§3.2.2, p. 86](https://www.math.uchicago.edu/~lawler/finbook.pdf#page=92). -/
@[expose] public noncomputable def selfLeftSum (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  let b (k : ℕ) := B (T * k / n) ω
  ∑ k ∈ range n, b k * (b (k + 1) - b k)

/-- **Trapezoidal self-integral sum.** For any real-valued process $B$, time $T\ge 0$, and
integer $n\ge 1$, set $t_k=kT/n$. The sum is
$\sum_{k<n}\frac{B_{t_k}+B_{t_{k+1}}}{2}(B_{t_{k+1}}-B_{t_k})$.
For $n=0$, the sum is empty and equals zero.

Source: Nualart, *Malliavin Calculus and Normal Approximations*, §4.6, Proposition 4.8,
[pp. 33–34](https://nualart.ku.edu/sites/nualart/files/documents/updated/Course_Malliavin_Calculus_accessible.pdf#page=34),
with both processes equal to $B$. -/
@[expose] public noncomputable def selfTrapezoidSum (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ)
    (ω : Ω) : ℝ :=
  let b (k : ℕ) := B (T * k / n) ω
  ∑ k ∈ range n, (b k + b (k + 1)) / 2 * (b (k + 1) - b k)

private lemma telescope (x : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, (x k + x (k + 1)) / 2 * (x (k + 1) - x k) = (x n ^ 2 - x 0 ^ 2) / 2 := by
  simp_rw [show ∀ a b : ℝ, (a + b) / 2 * (b - a) = b ^ 2 / 2 - a ^ 2 / 2 by intros; ring]
  rw [sum_range_sub (fun k ↦ x k ^ 2 / 2)]; ring

omit [MeasurableSpace Ω] in
private lemma mesh_identities (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    selfTrapezoidSum B T n ω = ((B T ω) ^ 2 - (B 0 ω) ^ 2) / 2 ∧
    selfLeftSum B T n ω = selfTrapezoidSum B T n ω -
      (∑ k ∈ range n, (sample B T n (k + 1) ω - sample B T n k ω) ^ 2) / 2 := by
  constructor
  · simpa [selfTrapezoidSum, sample, Nat.cast_add, Nat.cast_one, hn] using
      telescope (fun k ↦ sample B T n k ω) n
  · unfold selfLeftSum selfTrapezoidSum
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma left_limit (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    Tendsto (fun n ↦ eLpNorm (selfLeftSum B T n - fun ω ↦ ((B T ω) ^ 2 - T) / 2) 2 P)
      atTop (𝓝 0) := by
  let Q (n : ℕ) (ω : Ω) := ∑ k ∈ range n, (sample B T n (k + 1) ω - sample B T n k ω) ^ 2 - T
  have hQ : Tendsto (fun n ↦ eLpNorm (Q n) 2 P) atTop (𝓝 0) := by
    simpa only [Q, sample, Nat.cast_add, Nat.cast_one] using hB.tendsto_eLpNorm_sum_sq_sub T
  apply (show Tendsto (fun n ↦ ‖(-(1 / 2) : ℝ)‖ₑ * eLpNorm (Q n) 2 P) atTop (𝓝 0) from by
    simpa using ENNReal.Tendsto.const_mul hQ (a := ‖(-(1 / 2) : ℝ)‖ₑ)
      (Or.inr (by finiteness))).congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [← eLpNorm_const_smul]
  apply eLpNorm_congr_ae
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hz
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Q]
  rw [(mesh_identities T hn ω).2, (mesh_identities T hn ω).1, hz]
  ring

private noncomputable abbrev clip (m : ℕ) (x : ℝ) : ℝ :=
  Set.projIcc (-(m : ℝ)) m (neg_le_self (Nat.cast_nonneg m)) x

private lemma clip_lip (m : ℕ) (x y : ℝ) : |clip m x - clip m y| ≤ 1 * |x - y| := by
  simpa only [clip, Subtype.dist_eq, Real.dist_eq, NNReal.coe_one] using
    (LipschitzWith.projIcc (neg_le_self (Nat.cast_nonneg (α := ℝ) m))).dist_le_mul x y

private lemma clip_bound (m : ℕ) (x : ℝ) : |clip m x| ≤ m :=
  abs_le.mpr (Set.projIcc (-(m : ℝ)) m (neg_le_self (Nat.cast_nonneg m)) x).property

private lemma clip_eq {m : ℕ} {x : ℝ} (h : |x| ≤ m) : clip m x = x :=
  congrArg Subtype.val (Set.projIcc_of_mem (neg_le_self (Nat.cast_nonneg m)) (abs_le.mp h))

private lemma finite_energy (hB : IsPreBrownianReal B P)
    (hm : Measurable fun p : ℝ × Ω ↦ B p.1.toNNReal p.2) (T : ℝ≥0) :
    (∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) T, ‖B u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞ := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h (u : ℝ≥0) : (∫⁻ ω, ‖B u ω‖ₑ ^ 2 ∂P) = (u : ℝ≥0∞) := by
    have e := ofReal_variance (hB.hasLaw_eval u).hasGaussianLaw.memLp_two
    rw [(hB.hasLaw_eval u).variance_eq, variance_id_gaussianReal] at e
    simpa only [evariance, hB.integral_eval, sub_zero, ENNReal.ofReal_coe_nnreal] using e.symm
  rw [lintegral_lintegral_swap ((hm.comp measurable_swap).eNorm.pow_const 2).aemeasurable]
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc (g := fun _ ↦ (T : ℝ≥0∞)) ?_)
  · simp [Real.volume_Ioc]; finiteness
  · intro u hu; rw [h]; exact_mod_cast Real.toNNReal_le_iff_le_coe.2 hu.2

private lemma clip_approx (hB : IsPreBrownianReal B P)
    (hm : Measurable fun p : ℝ × Ω ↦ B p.1.toNNReal p.2) (T : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ integrandDist P B (fun u ω ↦ clip m (B u ω)) T) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_integrandDist_truncation hm T (finite_energy hB hm T)) (fun _ ↦ zero_le)
  intro m
  apply lintegral_mono
  intro ω
  apply lintegral_mono
  intro u
  let x := B u.toNNReal ω
  change ‖x - clip m x‖ₑ ^ 2 ≤ ‖truncation id m x - x‖ₑ ^ 2
  by_cases hx : x ∈ Ioc (-(m : ℝ)) m
  · have he : clip m x = x := clip_eq (abs_le.mpr ⟨hx.1.le, hx.2⟩)
    simp [he]
  · rw [truncation, Function.comp_apply, id_eq, indicator_of_notMem hx, zero_sub, eNorm_neg]
    apply pow_le_pow_left₀ (by positivity)
    simp only [Real.eNorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_le]
    have h₁ := le_abs_self x
    have h₂ := neg_abs_le x
    have h₃ := Nat.cast_nonneg (α := ℝ) m
    simp only [clip, Set.coe_projIcc]; grind

-- At each clipping level, choose a fine enough mesh to approximate the clipped process. The
-- mesh size tends to zero, while every continuous sample path eventually fits inside the clip.
private lemma identify_ito {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (hB : IsBrownianReal B P)
    (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P) (hm : Measurable fun p : ℝ≥0 × Ω ↦ B p.1 p.2) (T : ℝ≥0) :
    itoIntegral P F B B T =ᵐ[P] fun ω ↦ ((B T ω) ^ 2 - T) / 2 := by
  have hpre := hB.toIsPreBrownianReal
  have : IsProbabilityMeasure P := hpre.isGaussianProcess.isProbabilityMeasure
  have hm' := hm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hcm (m : ℕ) : Measurable (clip m) :=
    (continuous_subtype_val.comp continuous_projIcc).measurable
  let K (m n : ℕ) := ElementaryIntegrand.leftPoint F hBF (hcm m) (clip_bound m) T n
  have hmesh (m : ℕ) : Tendsto (fun n ↦ integrandDist P (K m n).toProcess
      (fun u ω ↦ clip m (B u ω)) T) atTop (𝓝 0) := by
    simp only [K, integrandDist, ElementaryIntegrand.toProcess_leftPoint]
    exact tendsto_lintegral_leftPointProcess_sub_sq hpre hm (clip_lip m) T
  have hex (m : ℕ) : ∃ n ≥ m + 1, integrandDist P (K m n).toProcess (fun u ω ↦ clip m (B u ω)) T ≤
      ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hε : (0 : ℝ≥0∞) < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by simp
    obtain ⟨n, hn, he⟩ :=
      ((eventually_ge_atTop (m + 1)).and ((hmesh m).eventually (gt_mem_nhds hε))).exists
    exact ⟨n, hn, he.le⟩
  choose N hN hKN using hex
  have hNat : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (Nat.le_succ m).trans (hN m)) tendsto_id
  have hKN' : Tendsto (fun m ↦ integrandDist P (K m (N m)).toProcess B T) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have h2 := clip_approx hpre hm' T
    have hlim := (ENNReal.Tendsto.const_mul h1 (a := 2) (Or.inr (by norm_num))).add
      (ENNReal.Tendsto.const_mul h2 (a := 2) (Or.inr (by norm_num)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero, zero_add, Function.comp_def] using hlim) (fun _ ↦ zero_le)
    intro m
    refine (integrandDist_le (Z := fun u ω ↦ clip m (B u ω))
      (K m (N m)).measurable_toProcess hm' ((hcm m).comp hm') T).trans ?_
    exact add_le_add (mul_le_mul_right (hKN m) _) le_rfl
  have hLp := tendsto_toL2_itoIntegral hpre hBF hInd (measurable_restrictIoc hm' T) hKN'
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hLp
  have htrue : Tendsto (fun m ↦ eLpNorm ((K m (N m)).itoIntegral B T - itoIntegral P F B B T)
      2 P) atTop (𝓝 0) := by
    refine hLp.congr' (.of_forall fun m ↦ eLpNorm_congr_ae ?_)
    have hM := (K m (N m)).memLp_itoIntegral hpre T
    simp only [toL2, hM, ↓reduceDIte]
    filter_upwards [hM.coeFn_toLp, itoIntegral_ae_eq P F B B T] with ω h₁ h₂
    simp only [Pi.sub_apply, h₁, h₂]
  obtain ⟨φ, hφ, hφlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := fun m ↦
    (K m (N m)).itoIntegral B T) (g := itoIntegral P F B B T)
      two_ne_zero htrue).exists_seq_tendsto_ae
  have hraw := (left_limit hpre T).comp (hNat.comp hφ.tendsto_atTop)
  obtain ⟨ψ, hψ, hψlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (f := fun j ↦ selfLeftSum B T (N (φ j))) (g := fun ω ↦ ((B T ω) ^ 2 - T) / 2)
    two_ne_zero hraw).exists_seq_tendsto_ae
  filter_upwards [hB.cont, hφlim, hψlim] with ω hc hi hr
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (K := Icc (0 : ℝ≥0) T) hc.abs.continuousOn
  obtain ⟨l, hl⟩ := exists_nat_ge C
  refine tendsto_nhds_unique ((hi.comp hψ.tendsto_atTop).congr' ?_) hr
  filter_upwards [((hφ.tendsto_atTop.comp hψ.tendsto_atTop).eventually_ge_atTop l)] with j hj
  let m := φ (ψ j)
  let n := N m
  change (K m n).itoIntegral B T ω = selfLeftSum B T n ω
  simp only [K, ElementaryIntegrand.itoIntegral_leftPoint]
  apply sum_congr rfl
  intro k hk
  have hu : T * k / n ≤ T := ElementaryIntegrand.mul_natCast_div_le_self (mem_range.1 hk).le
  have hb := hC (mem_image_of_mem (fun t ↦ |B t ω|) (show T * k / n ∈ Icc 0 T from ⟨zero_le, hu⟩))
  rw [clip_eq (hb.trans (hl.trans (by exact_mod_cast hj)))]
  simp only [Nat.cast_add, Nat.cast_one]

/-- **Itô and Stratonovich self-integrals of Brownian motion.** For standard real Brownian
motion $B$ in its jointly measurable version and $T>0$, the uniform-mesh left-point sums
converge in $L^2$ to the Itô integral
$\int_0^T B_t\,dB_t$, which equals $(B_T^2-T) / 2$ almost surely. The trapezoidal sums converge
in probability to $B_T^2/2$, so their Stratonovich limit exceeds the Itô integral by $T / 2$.

Sources:
- Lawler, *Stochastic Calculus: An Introduction with Applications*,
  [§3.2, (3.8), p. 96](https://www.math.uchicago.edu/~lawler/finbook.pdf#page=102),
  gives the value of the Itô integral. The uniform-mesh $L^2$ convergence is proved here.
- Nualart, *Malliavin Calculus and Normal Approximations*, §4.6, Proposition 4.8,
  [pp. 33–34](https://nualart.ku.edu/sites/nualart/files/documents/updated/Course_Malliavin_Calculus_accessible.pdf#page=34),
  specialized to Brownian motion as both integrand and integrator. -/
public theorem IsBrownianReal.ito_stratonovich_self (hB : IsBrownianReal B P)
    (hm : Measurable fun p : ℝ≥0 × Ω ↦ B p.1 p.2) {t : ℝ} (ht : 0 < t) :
    let T : ℝ≥0 := ⟨t, ht.le⟩
    let F := Filtration.natural B (fun t ↦ (hm.of_uncurry_left (x := t)).stronglyMeasurable)
    let I := itoIntegral P F B B T
    I =ᵐ[P] (fun ω ↦ ((B T ω) ^ 2 - T) / 2) ∧
      Tendsto (fun n ↦ eLpNorm (selfLeftSum B T n - I) 2 P) atTop (𝓝 0) ∧
      TendstoInMeasure P (selfTrapezoidSum B T) atTop (fun ω ↦ (B T ω) ^ 2 / 2) ∧
      (fun ω ↦ (B T ω) ^ 2 / 2) =ᵐ[P] (fun ω ↦ I ω + T / 2) := by
  intro T F I
  have hBmeas (t) := hm.of_uncurry_left (x := t)
  have hI := identify_ito hB (adapted_natural_of_measurable hBmeas)
    (hB.toIsPreBrownianReal.indep_natural hBmeas) hm T
  refine ⟨hI, (left_limit hB.toIsPreBrownianReal T).congr' (.of_forall fun n ↦ ?_), ?_, ?_⟩
  · apply eLpNorm_congr_ae
    filter_upwards [hI] with ω hω
    change selfLeftSum B T n ω - (((B T ω) ^ 2 - T) / 2) =
      selfLeftSum B T n ω - itoIntegral P F B B T ω
    rw [hω]
  · have : IsProbabilityMeasure P := (hB.hasLaw_eval T).isProbabilityMeasure
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      let b (k : ℕ) := B (T * k / n)
      have hb (k : ℕ) : Measurable (b k) := hBmeas _
      exact (Finset.measurable_sum (range n) fun k _ ↦
        (((hb k).add (hb (k + 1))).div_const 2).mul ((hb (k + 1)).sub (hb k))).aestronglyMeasurable
    · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hz
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp [(mesh_identities T hn ω).1, hz]
  · filter_upwards [hI] with ω hω
    change (B T ω) ^ 2 / 2 = itoIntegral P F B B T ω + T / 2
    rw [hω]
    ring

end ProbabilityTheory
