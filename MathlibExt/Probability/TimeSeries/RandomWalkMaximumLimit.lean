/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.TimeSeries.LocalSimilarity
import MathlibExt.Probability.Donsker
import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.OrnsteinUhlenbeck
import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs
import MathlibExt.Probability.CdfContinuityPoints
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.CompactOpen
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# The uniform half-normal limit of the maximum of an iid walk

The polygonal interpolation attains its maximum at a mesh point. The path supremum is
Lipschitz in the uniform metric, so Donsker's theorem and Brownian reflection identify
the limiting law without a lattice restriction. Continuity of the limit distribution
upgrades pointwise convergence to a uniform absolute error bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Set Topology Real
open scoped ENNReal NNReal ProbabilityTheory
open MathlibExt.Probability.DonskerWanted
namespace ProbabilityTheory.ReflectedWalk

private abbrev I := Set.Icc (0 : ℝ) 1
private abbrev Path := C(I, ℝ)
private abbrev peak (f : Path) := ⨆ t, f t
private lemma bounded (f : Path) : BddAbove (Set.range f) := (isCompact_range f.continuous).bddAbove
private lemma peak_cont : Continuous peak := by
  change Continuous (fun f : Path ↦ ⨆ t : I, f t)
  simpa only [Set.image_univ, iSup] using isCompact_univ.continuous_sSup
    (f := fun (f : Path) (t : I) ↦ f t) continuous_eval

private abbrev xs (x : ℕ → ℝ) (n : ℕ) := List.ofFn (fun i : Fin n ↦ x i.val)
private abbrev S (x : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, x i
private lemma take_sum (x : ℕ → ℝ) {j n : ℕ} (hj : j ≤ n) : ((xs x n).take j).sum = S x j := by
  rw [xs, List.sum_take_ofFn, Finset.sum_filter, Fin.sum_univ_eq_sum_range
    (fun i ↦ if i < j then x i else 0), ← Finset.sum_filter]
  have he : (range n).filter (· < j) = range j := by
    ext k; simp only [mem_filter, Finset.mem_range]; omega
  rw [he]

private lemma peak_mesh {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (hn : 0 < n) (ω : Ω) :
    peak (donskerProcess n X ω) = prefixMax (xs (fun i ↦ X i ω) n) / √n := by
  let x (i : ℕ) := X i ω
  let p := prefixMax (xs x n)
  have hb (j : ℕ) (hj : j ≤ n) : S x j ≤ p := by
    rw [← take_sum x hj]; exact sum_le_prefixMax_of_prefix (List.take_prefix _ _)
  apply le_antisymm
  · apply ciSup_le; intro t
    rw [donskerProcess_apply_eq _ _ _ _ hn.ne']
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    let a := (n : ℝ) * t.val; let j := ⌊a⌋₊
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) t.2.1
    have hj : j ≤ n := Nat.floor_le_of_le
      ((mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n)).trans_eq (mul_one _))
    change S x j + (if j < n then x j * (a - j) else 0) ≤ p
    by_cases h : j < n
    · rw [ite_eq_left h]; have h₁ := hb j hj; have h₂ := hb (j + 1) h
      change (∑ i ∈ range (j + 1), x i) ≤ _ at h₂; rw [sum_range_succ] at h₂
      have h₃ := Nat.floor_le ha; have h₄ := Nat.lt_floor_add_one a
      change (j : ℝ) ≤ a at h₃; change a < j + 1 at h₄
      rcases le_total (x j) 0 with hx | hx
      · linarith [mul_nonpos_of_nonpos_of_nonneg hx (sub_nonneg.2 h₃)]
      · have hm := mul_le_mul_of_nonneg_left (show a - j ≤ 1 by linarith) hx
        change (∑ i ∈ range j, x i) + _ ≤ _; linarith
    · rw [ite_eq_right h, add_zero]; exact hb _ hj
  -- Conversely a prefix attaining the discrete maximum is an actual polygon vertex.
  · obtain ⟨v, hv, hm⟩ := exists_prefix_sum_eq_prefixMax (xs x n)
    let k := v.length
    have hk : k ≤ n := by simpa [xs, k] using hv.length_le
    have he : S x k = p := by rw [← take_sum x hk, ← List.prefix_iff_eq_take.1 hv]; exact hm
    let t : I := ⟨k / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (by exact_mod_cast hn)).2 (by exact_mod_cast hk)⟩
    have hnt : (n : ℝ) * t.val = k := by dsimp [t]; field_simp
    have ht : donskerProcess n X ω t = p / √n := by
      rw [donskerProcess_apply_eq _ _ _ _ hn.ne', hnt, Nat.floor_natCast]
      simp only [sub_self, mul_zero, ite_self, add_zero]; exact congrArg (· / √(n : ℝ)) he
    rw [← ht]; exact le_ciSup (bounded _) t

private lemma prefix_div (l : List ℝ) {σ : ℝ} (hσ : 0 < σ) :
    prefixMax (l.map (· / σ)) = prefixMax l / σ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, prefixMax_cons, ih]; rw [← add_div, ← max_div_div_right hσ.le]; simp

private lemma uniform_cdf {F : ℝ → ℝ} {V : ℕ → ℝ → ℝ}
    (hF : Continuous F) (hFm : Monotone F) (htop : Tendsto F atTop (𝓝 1))
    (hF1 : ∀ x, F x ≤ 1) (hV : ∀ n, Monotone (V n)) (hV1 : ∀ n x, V n x ≤ 1)
    (hpt : ∀ x, Tendsto (fun n ↦ V n x) atTop (𝓝 (F x))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → |V n x - F x| < ε := by
  let e := ε / 4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨R, hR, hFR⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htop.eventually (eventually_gt_nhds (show 1 - e < 1 by linarith)))).exists
  let K := Set.Icc 0 (R + 1)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := K) hF.continuousOn) e he
  let d := min (δ / 2) (1 / 2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hdδ : d < δ := (min_le_left ..).trans_lt (half_lt_self hδ)
  have hd1 : d ≤ 1 := (min_le_right ..).trans (by norm_num)
  -- A single cutoff controls all grid points. Monotonicity sandwiches the intervening CDFs.
  let grid := range (⌊R / d⌋₊ + 2)
  have hg := grid.eventually_all.2 (fun i _ ↦ Metric.tendsto_nhds.1 (hpt ((i : ℝ) * d)) e he)
  filter_upwards [hg, Metric.tendsto_nhds.1 (hpt R) e he] with n hn hnR x hx
  rw [Real.dist_eq, abs_lt] at hnR; rw [abs_lt]
  by_cases hh : R ≤ x
  · have h₁ := hV n hh; have h₂ := hFm hh; dsimp [e] at *; constructor <;> linarith [hF1 x, hV1 n x]
  · let j := ⌊x / d⌋₊
    have hj : j ≤ ⌊R / d⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right (le_of_not_ge hh) hd.le)
    have hlo : (j : ℝ) * d ≤ x := (le_div_iff₀ hd).1 (Nat.floor_le (div_nonneg hx hd.le))
    have hhi : x < ((j : ℝ) + 1) * d := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one _)
    have hxK : x ∈ K := ⟨hx, by linarith⟩
    have hlK : (j : ℝ) * d ∈ K := ⟨by positivity, hlo.trans hxK.2⟩
    have huK : ((j : ℝ) + 1) * d ∈ K := ⟨by positivity, by rw [add_mul, one_mul]; linarith⟩
    have hsucc : ((j : ℝ) + 1) * d = j * d + d := by ring
    have ha := hu _ hlK _ hxK (show dist ((j : ℝ) * d) x < δ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hsucc])
    have hb := hu _ huK _ hxK (show dist (((j : ℝ) + 1) * d) x < δ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hsucc])
    have h₁ := hn j (Finset.mem_range.2 (by omega))
    have h₂ := hn (j + 1) (Finset.mem_range.2 (by omega))
    rw [Nat.cast_succ] at h₂
    simp only [Real.dist_eq, abs_lt] at ha hb h₁ h₂; dsimp [e] at *
    constructor <;> linarith [hV n hlo, hV n hhi.le]

private abbrev G := gaussianReal 0 1
private abbrev halfLaw := G.map (fun x : ℝ ↦ |x|)
private instance : IsProbabilityMeasure halfLaw :=
  (Measure.isProbabilityMeasure_map_iff continuous_abs.measurable.aemeasurable).2 inferInstance
private lemma half_atom (y : ℝ) : halfLaw {y} = 0 := by
  have : NullSingletonClass G := nullSingletonClass_gaussianReal one_ne_zero
  rw [show halfLaw {y} = G ((fun x : ℝ ↦ |x|) ⁻¹' {y}) from
    Measure.map_apply continuous_abs.measurable (measurableSet_singleton _)]
  refine measure_mono_null (t := {y} ∪ {-y}) ?_
    (measure_union_null (measure_singleton _) (measure_singleton _))
  exact fun _ hx ↦ eq_or_eq_neg_of_abs_eq hx

private lemma half_cdf (y : ℝ) : cdf halfLaw y = LocalSimilarity.halfNormalCDF y := by
  rw [cdf_eq_real, halfLaw, map_measureReal_apply continuous_abs.measurable measurableSet_Iic]
  change G.real _ = G.real _
  congr 1; ext x; exact abs_le

private lemma brownian_peak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t ↦ B t ω)) {Y : Ω → Path}
    (he : ∀ᵐ ω ∂P, ∀ t : I, Y ω t = B (iccToNNReal t) ω) : P.map (peak ∘ Y) = halfLaw := by
  let supB (ω : Ω) := ⨆ s : Set.Icc (0 : ℝ≥0) 1, B s ω
  have hp : peak ∘ Y =ᵐ[P] supB := by
    filter_upwards [he] with ω hω; change (⨆ t : I, Y ω t) = _
    simp_rw [hω]; apply congrArg sSup; ext x
    change (∃ t : I, B (iccToNNReal t) ω = x) ↔ ∃ s : Set.Icc (0 : ℝ≥0) 1, B s ω = x
    constructor
    · rintro ⟨t, ht⟩; exact ⟨⟨iccToNNReal t, zero_le, t.2.2⟩, ht⟩
    · rintro ⟨s, hs⟩; exact ⟨⟨(s.val : ℝ), s.val.coe_nonneg, s.2.2⟩, hs⟩
  rw [Measure.map_congr hp, show P.map supB = P.map (fun ω ↦ |B 1 ω|) from
    MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.map_iSup_eq_map_abs
      hB hm hc zero_lt_one]
  change P.map ((fun x : ℝ ↦ |x|) ∘ B 1) = _
  rw [← Measure.map_map continuous_abs.measurable (hm 1),
    (hB.toIsPreBrownianReal.hasLaw_eval 1).map_eq]

/-- **Uniform Erdős–Kac limit for the running maximum of a random walk.**
Let $S_0=0$ and let $S_j$ be the sum of the first $j$ independent, identically distributed real
increments, each with mean zero and variance $\sigma^2$, where $0<\sigma<\infty$. Put
$M_m=\max_{0\le j\le m} S_j$. The distribution function of $M_m/(\sigma\sqrt m)$ converges to
that of the absolute value of a standard normal variable, uniformly over all thresholds $y\ge0$.

Sources:
- P. Erdős and M. Kac, *On certain limit theorems of the theory of probability*,
  [Theorem I, p. 292](https://combinatorica.hu/~p_erdos/1946-02.pdf#page=1), for the pointwise
  limit of the one-sided maximum of a centered unit-variance walk.
- W. E. Durno, N. W. Hanson, K. M. Konwar and S. J. Hallam, *Expanding the boundaries of local
  similarity analysis*,
  [Theorem 3 and the display below, p. 4](https://doi.org/10.1186/1471-2164-14-S1-S3),
  for the uniform limit, credited there to Nevzorov and Petrov. Their maximum starts at the first
  partial sum; including zero does not change the event at a nonnegative threshold. -/
public theorem prefixMax_halfNormal_uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hIndep : iIndepFun Z μ) (hLaw : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    (h₂ : MemLp (Z 0) 2 μ) (hMean : ∫ ω, Z 0 ω ∂μ = 0)
    (hVar : variance (Z 0) μ = σ ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ y : ℝ, 0 ≤ y →
      |μ.real {ω | prefixMax (List.ofFn fun k : Fin m => Z k ω) ≤ σ * Real.sqrt m * y} -
        LocalSimilarity.halfNormalCDF y| < ε := by
  -- Donsker uses measurable coordinates; the hypotheses only give a.e. measurability.
  let a (i : ℕ) := (hLaw i).aemeasurable_fst
  let V (i : ℕ) := (a i).mk (Z i)
  let X (i : ℕ) (ω : Ω) := σ⁻¹ * V i ω
  have hae (i : ℕ) : Z i =ᵐ[μ] V i := (a i).ae_eq_mk
  have hid (i : ℕ) : IdentDistrib (Z i) (V i) μ μ := IdentDistrib.of_ae_eq (a i) (hae i)
  have hXm (i : ℕ) : Measurable (X i) := (a i).measurable_mk.const_mul _
  have hXi : iIndepFun X μ := (hIndep.congr hae).comp (fun _ x ↦ σ⁻¹ * x)
    (fun _ ↦ measurable_id.const_mul _)
  have hXd (i : ℕ) : IdentDistrib (X i) (X 0) μ μ :=
    (((hid i).symm.trans (hLaw i)).trans (hid 0)).comp (measurable_id.const_mul _)
  have hX₂ : MemLp (X 0) 2 μ := ((hid 0).memLp_iff.1 h₂).const_mul _
  have hX₀ : (∫ ω, X 0 ω ∂μ) = 0 := by
    dsimp only [X]; rw [integral_const_mul, ← (hid 0).integral_eq, hMean, mul_zero]
  have hXv : variance (X 0) μ = 1 := by
    dsimp only [X]; rw [variance_const_mul, ← (hid 0).variance_eq, hVar]; field_simp
  obtain ⟨P, hpre⟩ := exists_isPreBrownianReal_eval
  have : IsProbabilityMeasure P := hpre.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B, hmB, hcont,-, hB⟩ := hpre.exists_isBrownianReal_modification measurable_pi_apply
  obtain ⟨Y, hY, hD⟩ := donsker_invariance_principle X hXm hXi hXd
    (hX₂.integrable (by norm_num)) hX₂ hX₀ hXv B hB
  have hM := hD.continuous_comp peak_cont
  have hmap := brownian_peak hB hmB hcont hY
  let F (n : ℕ) (y : ℝ) := μ.real {ω | prefixMax (xs (fun i ↦ Z i ω) n) ≤ σ * √n * y}
  have hpt (y : ℝ) : Tendsto (fun n ↦ F n y) atTop (𝓝 (cdf halfLaw y)) := by
    have hbd : (P.map (peak ∘ Y)) (frontier (Set.Iic y)) = 0 := by
      rw [hmap, frontier_Iic]; exact half_atom _
    have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hM.tendsto
      (E := Set.Iic y) (by exact hbd)
    change Tendsto (fun n ↦ (μ.map (peak ∘ donskerProcess n X)) (Set.Iic y)) atTop
      (𝓝 ((P.map (peak ∘ Y)) (Set.Iic y))) at hp
    rw [hmap] at hp
    have hh := (ENNReal.tendsto_toReal (measure_ne_top halfLaw (Set.Iic y))).comp hp
    rw [cdf_eq_real]; apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change ((μ.map (peak ∘ donskerProcess n X)) (Set.Iic y)).toReal = _
    rw [Measure.map_apply_of_aemeasurable (hM.forall_aemeasurable n) measurableSet_Iic]
    apply measureReal_congr; filter_upwards [ae_all_iff.2 hae] with ω hω
    change peak (donskerProcess n X ω) ≤ y ↔ prefixMax (xs (fun i ↦ Z i ω) n) ≤ σ * √n * y
    rw [peak_mesh X n hn ω]
    have he : xs (fun i ↦ X i ω) n = (xs (fun i ↦ Z i ω) n).map (· / σ) := by
      rw [xs, xs, List.map_ofFn]; congr 1; funext i; dsimp [X]; rw [← hω i]; ring
    rw [he, prefix_div _ hσ, div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hn)),
      div_le_iff₀ hσ]; ring_nf
  have hFc : Continuous (cdf halfLaw) := continuous_iff_continuousAt.2 fun y ↦
    (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
      _ _).2 (half_atom y)
  intro ε hε
  have hu := uniform_cdf hFc (cdf halfLaw).mono (tendsto_cdf_atTop halfLaw) (cdf_le_one halfLaw)
    (V := F) (fun n _ _ h ↦ measureReal_mono (μ := μ) fun ω hω ↦
      hω.trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ σ * √(n : ℝ))))
    (fun _ _ ↦ measureReal_le_one) hpt ε hε
  simpa only [half_cdf] using hu

end ProbabilityTheory.ReflectedWalk
