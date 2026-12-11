/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CentralLimitTheorem
import MathlibExt.Probability.Donsker
import MathlibExt.Probability.Statistics.Slutsky
import Mathlib.Tactic

/-!
# Anscombe's theorem and the random-sum central limit theorem

The random index may inspect the entire sequence. A local oscillation estimate replaces
optional stopping. For independent sums we obtain this estimate on one deterministic block
containing both indices, using Etemadi's maximal inequality and the variance of a partial sum.
-/

noncomputable section
namespace ProbabilityTheory.Anscombe
open MeasureTheory Filter Real Set Topology Finset
open scoped ENNReal NNReal ProbabilityTheory

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {l : Filter I} [l.IsCountablyGenerated]

private abbrev osc (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (d e : ℝ) :=
  {ω | ∃ k : ℕ, |(k : ℝ) - n| < d * n ∧ e < |F n k ω - F n n ω|}

private lemma selectMeas {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    {N : Ω → ℕ} (hN : Measurable N) : Measurable fun ω ↦ Y (N ω) ω :=
  (measurable_from_prod_countable_left (f := fun p : Ω × ℕ ↦ Y p.2 p.1) hY).comp
    (measurable_id.prodMk hN)

private lemma transfer (F : ℕ → ℕ → Ω → ℝ) (N : I → Ω → ℕ) (b : I → ℝ)
    (hb : Tendsto b l atTop) (hN : ∀ i, Measurable (N i))
    (hr : TendstoInMeasure P (fun i ω ↦ (N i ω : ℝ) / b i) l (fun _ ↦ 1))
    (hF : ∀ n k, Measurable (F n k))
    (ho : ∀ e > 0, ∀ η > 0, ∃ d > 0, ∀ᶠ n in atTop, P.real (osc F n d e) < η)
    {Y : Ω' → ℝ} (h : TendstoInDistribution (fun n ↦ F n n) atTop Y (fun _ ↦ P) Q) :
    TendstoInDistribution (fun i ω ↦ F ⌊b i⌋₊ (N i ω) ω) l Y (fun _ ↦ P) Q := by
  let m i := ⌊b i⌋₊
  have hm : Tendsto m l atTop := tendsto_nat_floor_atTop.comp hb
  have hm' : Tendsto (fun i ↦ (m i : ℝ) / b i) l (𝓝 1) := tendsto_nat_floor_div_atTop.comp hb
  have hd : TendstoInDistribution (fun i ↦ F (m i) (m i)) l Y (fun _ ↦ P) Q :=
    h.comp_tendsto hm
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ hd _
    (fun i ↦ (selectMeas (hF _) (hN i)).aemeasurable)
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  refine tendsto_order.2
    ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg, ?_⟩
  intro η hη; obtain ⟨d, hd₀, hos⟩ := ho (ε / 2) (by positivity) (η / 2) (by positivity)
  have hrare := (tendstoInMeasure_iff_measureReal_norm.1 hr (d / 4) (by positivity)).eventually
    (eventually_lt_nhds (half_pos hη))
  let bad i := {ω | d / 4 ≤ |(N i ω : ℝ) / b i - 1|}
  have hnear := (Metric.tendsto_nhds.1 hm' (d / 4) (by positivity))
  filter_upwards [hm.eventually hos, hrare, hnear,
    hm'.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hb.eventually (eventually_gt_atTop 0)] with i hi hri hni hhalf hbi
  -- Off the bad clock event, both indices belong to the same oscillation window.
  have hsub : {ω | ε ≤ |F (m i) (N i ω) ω - F (m i) (m i) ω|} ⊆ bad i ∪ osc F (m i) d (ε / 2) := by
    intro ω hω; by_cases hh : ω ∈ bad i
    · exact Or.inl hh
    · change ¬ d / 4 ≤ _ at hh
      refine Or.inr ⟨N i ω, ?_, (half_lt_self hε).trans_le hω⟩
      rw [Real.dist_eq] at hni
      have hdiff := abs_sub_le ((N i ω : ℝ) / b i) 1 ((m i : ℝ) / b i)
      rw [abs_sub_comm 1, ← sub_div, abs_div, abs_of_pos hbi] at hdiff
      have hh' : |(N i ω : ℝ) - m i|/b i < d * ((m i : ℝ) / b i) := by
        linarith [mul_lt_mul_of_pos_left hhalf hd₀, not_le.1 hh]
      rwa [← mul_div_assoc, div_lt_div_iff_of_pos_right hbi] at hh'
  change P.real (bad i) < η / 2 at hri
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs]
  exact (measureReal_mono (μ := P) hsub).trans_lt
    ((measureReal_union_le _ _).trans_lt (by linarith))

/-- **Anscombe's random-index theorem.** Let real random variables $Y_n$ converge in law to
$Y$. For every $e,\eta>0$, suppose some $d>0$ makes the probability that there exists a
$k$ with $|k-n|<dn$ and $|Y_k-Y_n|>e$ less than $\eta$ for all sufficiently large $n$. If
$b(t)\to\infty$ and $N(t)/b(t)\to1$ in probability, then $Y_{N(t)}$ converges in law to $Y$.
The indices need not be independent of the variables.

Sources:
- F. J. Anscombe (1952), as stated by B. Berckmoes in
  [Theorem 1.1, pp. 1–2](https://arxiv.org/pdf/1612.05104v3#page=2), for sequences of indices
  and diverging reference sizes, not necessarily increasing.
- A. Gut, *Anscombe's Theorem 60 Years Later*, Uppsala report 2011:14,
  [Theorem 2.1 and Remarks 2.1–2.2, p. 3](https://uu.diva-portal.org/smash/get/diva2:438123/FULLTEXT01.pdf#page=5),
  for the continuous-time formulation and absence of independence assumptions. The version here
  allows nonnegative indices and convergence along any countably generated filter. -/
public theorem _root_.ProbabilityTheory.anscombe_random_index
    {Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hY : ∀ n, Measurable (Y n))
    (h : TendstoInDistribution Y atTop Z (fun _ ↦ P) Q)
    (hosc : ∀ e > 0, ∀ η > 0, ∃ d > 0, ∀ᶠ n : ℕ in atTop,
      P.real {ω | ∃ k : ℕ, |(k : ℝ) - n| < d * n ∧ e < |Y k ω - Y n ω|} < η)
    {N : I → Ω → ℕ} (hN : ∀ i, Measurable (N i)) {b : I → ℝ} (hb : Tendsto b l atTop)
    (hr : TendstoInMeasure P (fun i ω ↦ (N i ω : ℝ) / b i) l (fun _ ↦ 1)) :
    TendstoInDistribution (fun i ω ↦ Y (N i ω) ω) l Z (fun _ ↦ P) Q :=
  transfer (fun _ k ↦ Y k) N b hb hN hr (fun _ ↦ hY) hosc h

private abbrev S (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) := ∑ i ∈ range k, X i ω
private abbrev row (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) := S X k ω / √n

private lemma max_bound (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (hI : iIndepFun X P)
    (h₂ : ∀ j, MemLp (X j) 2 P) (hm : ∀ j, P[X j] = 0) (hv : ∀ j, Var[X j; P] = 1)
    (n : ℕ) {a : ℝ} (ha : 0 < a) :
    P.real {ω | ∃ k ∈ range (n + 1), 3 * a ≤ |S X k ω|} ≤ 3 * (n / a ^ 2) := by
  have hE := MathlibExt.Probability.DonskerWanted.etemadi_maximal_inequality X hX hI n a
  have htail (k : ℕ) (hk : k ∈ range (n + 1)) :
      P {ω | a ≤ |S X k ω|} ≤ ENNReal.ofReal (n / a ^ 2) := by
    have hvk : Var[S X k; P] = k := by
      have he : S X k = ∑ i ∈ range k, X i := by funext ω; simp [S, Finset.sum_apply]
      rw [he]
      rw [IndepFun.variance_sum (fun i _ ↦ h₂ i) (fun _ _ _ _ hij ↦ hI.indepFun hij)]; simp [hv]
    have hmk : P[S X k] = 0 := by
      unfold S; rw [integral_finsetSum _ fun i _ ↦ (h₂ i).integrable (by norm_num)]; simp [hm]
    have hh := meas_ge_le_variance_div_sq (memLp_finsetSum (range k) fun i _ ↦ h₂ i) ha
    change P {ω | a ≤ |S X k ω - P[S X k]|} ≤ _ at hh
    rw [hmk] at hh; simp only [sub_zero] at hh
    apply hh.trans; apply ENNReal.ofReal_le_ofReal; change Var[S X k; P]/a ^ 2 ≤ _
    rw [hvk]; gcongr; exact_mod_cast (show k ≤ n by simpa using mem_range.1 hk)
  have hh := hE.trans (mul_le_mul_right (iSup_le fun k ↦ iSup_le fun hk ↦ htail k hk) 3)
  have ht : (3 * ENNReal.ofReal (n / a ^ 2)) ≠ ⊤ := by finiteness
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (n : ℝ) / a ^ 2)] using ENNReal.toReal_mono ht hh

private lemma walk_osc (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (hI : iIndepFun X P)
    (h₂ : ∀ j, MemLp (X j) 2 P) (hm : ∀ j, P[X j] = 0) (hv : ∀ j, Var[X j; P] = 1) :
    ∀ e > 0, ∀ η > 0, ∃ d > 0, ∀ᶠ n in atTop, P.real (osc (row X) n d e) < η := by
  intro e he η hη
  let d := η * e ^ 2 / 1000
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d, hd, ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ d * (n : ℝ)) atTop atTop :=
    Tendsto.pos_mul_atTop hd tendsto_const_nhds tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop 1), eventually_gt_atTop (0 : ℕ)] with n hdn hn
  -- Measure both sums from a common left endpoint. The full block has length at most 2L.
  let L := ⌈d * n⌉₊
  let start := n - L
  let U (i : ℕ) := X (start + i)
  let a := e * √n / 6
  have ha : 0 < a := by dsimp [a]; positivity
  have hmax := max_bound U (fun i ↦ hX _) (hI.precomp (fun _ _ h ↦ Nat.add_left_cancel h))
    (fun i ↦ h₂ _) (fun i ↦ hm _) (fun i ↦ hv _) (2 * L) ha
  have hsub : osc (row X) n d e ⊆ {ω | ∃ j ∈ range (2 * L + 1), 3 * a ≤ |S U j ω|} := by
    rintro ω ⟨k, hk, hos⟩
    have hl : |(k : ℝ) - n| ≤ (L : ℝ) := hk.le.trans (Nat.le_ceil _)
    obtain ⟨h₁, h₂'⟩ := abs_le.1 hl
    have hkn : k ≤ n + L := by exact_mod_cast (by linarith : (k : ℝ) ≤ n + L)
    have hnk : n ≤ k + L := by exact_mod_cast (by linarith : (n : ℝ) ≤ k + L)
    have eqb (j) (hj : start ≤ j) : S X j ω = S X start ω + S U (j - start) ω := by
      conv_lhs => rw [← Nat.add_sub_of_le hj]; exact Finset.sum_range_add ..
    have hns : start ≤ n := Nat.sub_le ..
    have hks : start ≤ k := by dsimp [start]; omega
    have hdiff : e * √n < |S U (k - start) ω - S U (n - start) ω| := by
      change e < |S X k ω / √n - S X n ω / √n| at hos
      rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
        lt_div_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hn)), eqb k hks, eqb n hns,
        add_sub_add_left_eq_sub] at hos
      exact hos
    have hlarge : 3 * a ≤ |S U (k - start) ω| ∨ 3 * a ≤ |S U (n - start) ω| := by
      by_contra! hh; have ht := abs_sub (S U (k - start) ω) (S U (n - start) ω)
      dsimp [a] at hh; linarith
    rcases hlarge with h | h
    · exact ⟨k - start, mem_range.2 (by dsimp [start]; omega), h⟩
    · exact ⟨n - start, mem_range.2 (by dsimp [start]; omega), h⟩
  refine (measureReal_mono (μ := P) hsub).trans_lt (hmax.trans_lt ?_)
  have hL : (L : ℝ) < 2 * d * n := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ d * n by positivity)
    change (L : ℝ) < d * n + 1 at hh; linarith
  have hsq : a ^ 2 = e ^ 2 * n / 36 := by
    dsimp [a]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsq, Nat.cast_mul, Nat.cast_ofNat]; have hen : 0 < e ^ 2 * (n : ℝ) := by positivity
  field_simp; dsimp [d] at hL; nlinarith

private lemma rescale {A B D : I → Ω → ℝ} {Y : Ω' → ℝ}
    (hA : TendstoInDistribution A l Y (fun _ ↦ P) Q) (hB : TendstoInMeasure P B l (fun _ ↦ 1))
    (hm : ∀ i, Measurable (B i)) (hD : ∀ i, Measurable (D i))
    (he : ∀ᶠ i in l, ∀ ω, A i ω * B i ω = D i ω) :
    TendstoInDistribution D l Y (fun _ ↦ P) Q := by
  have h : TendstoInDistribution (fun i ω ↦ A i ω * B i ω) l Y (fun _ ↦ P) Q := by
    simpa only [one_mul] using hA.mul_of_tendstoInMeasure_const hB (fun i ↦ (hm i).aemeasurable)
  exact h.congr_eventually (fun i ↦ (hD i).aemeasurable) (he.mono fun _ hi ↦ ae_of_all _ hi)

/-- **Rényi's central limit theorem for randomly indexed sums.** Let $S_k$ be the sum of the
first $k$ centered i.i.d. real variables, whose common law has finite positive
variance $\sigma^2$. If $b(t)\to\infty$ and $N(t)/b(t)\to1$ in probability, then both
$S_{N(t)}/(\sigma\sqrt{b(t)})$ and $S_{N(t)}/(\sigma\sqrt{N(t)})$ converge in law to the
standard normal distribution. No independence or stopping-time assumption on $N(t)$ is needed.

Sources:
- A. Rényi (1957), [§1, Theorem 1, (1.1), pp. 193–194](https://static.renyi.hu/renyi_cikkek/1957_on_the_asymptotic_distribution_of_the_sum_of_a_random_number_of_independent_random_variables.pdf#page=2),
  for the random denominator when the summands have variance one.
- A. Gut, *Anscombe's Theorem 60 Years Later*, Uppsala report 2011:14,
  [§1, p. 2](https://uu.diva-portal.org/smash/get/diva2:438123/FULLTEXT01.pdf#page=4) and
  [Theorem 2.3 and Remark 2.5, p. 3](https://uu.diva-portal.org/smash/get/diva2:438123/FULLTEXT01.pdf#page=5).
  Gut states both limits at linear scale and notes the extension to increasing scales. The
  version here allows any diverging scale and nonnegative indices along a countably generated
  filter; at index zero the normalized sum is zero. -/
public theorem _root_.ProbabilityTheory.renyi_random_sum_clt
    (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (hid : ∀ j, IdentDistrib (X j) (X 0) P P) (h₂ : MemLp (X 0) 2 P)
    (hmean : P[X 0] = 0) (hv : 0 < Var[X 0; P])
    {N : I → Ω → ℕ} (hN : ∀ i, Measurable (N i)) {b : I → ℝ} (hb : Tendsto b l atTop)
    (hr : TendstoInMeasure P (fun i ω ↦ (N i ω : ℝ) / b i) l (fun _ ↦ 1)) :
    let σ := √Var[X 0; P]
    let U (i : I) (ω : Ω) := ∑ j ∈ range (N i ω), X j ω
    TendstoInDistribution (fun i ω ↦ U i ω / (σ * √(b i))) l id (fun _ ↦ P) (gaussianReal 0 1) ∧
    TendstoInDistribution (fun i ω ↦ U i ω / (σ * √(N i ω))) l id (fun _ ↦ P)
      (gaussianReal 0 1) := by
  intro σ U
  let W (j : ℕ) (ω : Ω) := σ⁻¹ * X j ω
  have hs : 0 < σ := Real.sqrt_pos.2 hv
  have hsq : σ ^ 2 = Var[X 0; P] := Real.sq_sqrt hv.le
  have hW (j) : Measurable (W j) := (hX j).const_mul _
  have hWi : iIndepFun W P := hi.comp (fun _ y ↦ σ⁻¹ * y) (fun _ ↦ measurable_id.const_mul _)
  have hWd (j) : IdentDistrib (W j) (W 0) P P := (hid j).comp (measurable_id.const_mul σ⁻¹)
  have hWp (j) : MemLp (W j) 2 P := ((hid j).memLp_iff.2 h₂).const_mul _
  have hWm (j) : P[W j] = 0 := by
    dsimp only [W]; rw [integral_const_mul, (hid j).integral_eq, hmean, mul_zero]
  have hWv (j) : Var[W j; P] = 1 := by
    dsimp only [W]; rw [variance_const_mul, (hid j).variance_eq, ← hsq]; field_simp
  have hW₁ : P[W 0 ^ 2] = 1 := by have hh := variance_eq_sub (hWp 0); rw [hWm, hWv] at hh; linarith
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum
    (MeasurePreserving.id (gaussianReal 0 1)).hasLaw
    (hWm 0) hW₁ hWi hWd
  have hclt' : TendstoInDistribution (fun n ↦ row W n n) atTop id
      (fun _ ↦ P) (gaussianReal 0 1) := by
    change TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ k ∈ range n, W k ω) / √n) _ _ _ _
    simpa only [div_eq_inv_mul] using hclt
  let m i := ⌊b i⌋₊
  have hA := transfer (row W) N b hb hN hr
    (fun n k ↦ (Finset.measurable_fun_sum _ fun j _ ↦ hW j).div_const _)
    (walk_osc W hW hWi hWp hWm hWv) hclt'
  have hsu (k) (ω) : S W k ω = σ⁻¹ * S X k ω := by simp only [W, S, Finset.mul_sum]
  have hU (i) : Measurable (U i) :=
    selectMeas (fun k ↦ Finset.measurable_fun_sum _ fun j _ ↦ hX j) (hN i)
  have hD (i) : Measurable fun ω ↦ U i ω / (σ * √(b i)) := (hU i).div_const _
  have hrat : Tendsto (fun i ↦ (m i : ℝ) / b i) l (𝓝 1) := tendsto_nat_floor_div_atTop.comp hb
  have hroot : Tendsto (fun i ↦ √((m i : ℝ) / b i)) l (𝓝 1) := by
    simpa only [Real.sqrt_one, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hrat
  have hm : Tendsto m l atTop := tendsto_nat_floor_atTop.comp hb
  have hdet := rescale hA (tendstoInMeasure_const_of_tendsto hroot)
    (fun i ↦ measurable_const) hD (by
    filter_upwards [hm.eventually (eventually_gt_atTop 0),
      hb.eventually (eventually_gt_atTop 0)] with i hmi hbi
    intro ω; change row W (m i) (N i ω) ω * _ = _; rw [row, hsu, Real.sqrt_div (by positivity)]
    change _ = S X (N i ω) ω / _
    field_simp [hs.ne', (Real.sqrt_pos.2 (by exact_mod_cast hmi : 0 < (m i : ℝ))).ne'])
  refine ⟨hdet, ?_⟩
  -- Changing to the observed sample size only requires continuity at the limiting ratio 1.
  let f (x : ℝ) := (√x)⁻¹
  have hf : ContinuousAt f 1 := Real.continuous_sqrt.continuousAt.inv₀ (by norm_num)
  have hfac := hr.comp_const_of_continuousAt hf
  rw [show f 1 = 1 by norm_num [f]] at hfac
  have hNm (i) : Measurable (fun ω ↦ (N i ω : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hN i)
  apply rescale hdet hfac (fun i ↦ (Real.continuous_sqrt.measurable.comp ((hNm i).div_const _)).inv)
    (fun i ↦ (hU i).div ((Real.continuous_sqrt.measurable.comp (hNm i)).const_mul _))
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hbi
  intro ω; change U i ω / (σ * √(b i)) * (√((N i ω : ℝ) / b i))⁻¹ = U i ω / (σ * √(N i ω))
  rw [Real.sqrt_div (by positivity), inv_div]; by_cases hn : N i ω = 0
  · simp [hn]
  · field_simp [hs.ne', (Real.sqrt_pos.2 hbi).ne',
      (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))).ne']

end ProbabilityTheory.Anscombe
