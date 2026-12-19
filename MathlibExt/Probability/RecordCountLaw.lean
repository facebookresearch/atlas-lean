/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RecordTimes
import all MathlibExt.Probability.RecordTimes
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import MathlibExt.Combinatorics.Enumerative.Stirling
import all MathlibExt.Probability.Distributions.PoissonBinomialEventCount
import MathlibExt.Probability.LindebergFeller
import Mathlib.Probability.Independence.Integration
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

/-!
# The finite law and Gaussian fluctuations of the number of records

Write the record count as a sum of independent, unequal Bernoulli variables. Reading their
parameters in reverse order gives the unsigned Stirling recurrence. In the central range,
normalizing the centered indicators by the square root of the logarithm gives a bounded
triangular array with limiting total variance one.
-/

open MeasureTheory Finset Filter Topology

noncomputable section
namespace ProbabilityTheory

private abbrev rate (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
private abbrev rates (n : ℕ) (i : Fin n) := rate i.rev.val

private lemma pmf_records (n j : ℕ) :
    poissonBinomialPMF (rates n) j = (Nat.stirlingFirst n j : ℝ) / n.factorial := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [poissonBinomialPMF]
    | succ j => rw [poissonBinomialPMF_eq_zero_of_lt _ (by omega)]; simp
  | succ n ih =>
    have hr : rates (n + 1) = Fin.cons (rate n) (rates n) := by
      funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [rates]
    rw [hr]; cases j with
    | zero =>
      rw [poissonBinomialPMF_cons_zero, ih, Nat.stirlingFirst_succ_zero]
      cases n <;> simp [rate]
    | succ j =>
      rw [poissonBinomialPMF_cons_succ, ih, ih, Nat.stirlingFirst_succ_succ, Nat.factorial_succ]
      push_cast; dsimp only [rate]; field_simp; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ}

/-- **Exact record-count law and permutation cycles.**
Let $X_0,X_1,\dots$ be an infinite sequence of real random variables, mutually independent
and all with the same law, whose distribution function is continuous. For all natural numbers
$n$ and $j$, let $R_n$ be the number of strict upper records among the first $n$ observations
$X_0,\dots,X_{n-1}$, so that $R_0=0$. The probability that $R_n=j$ is $c(n,j)/n!$, where $c$
denotes the unsigned Stirling numbers of the first kind, and it also equals the fraction of
permutations of $n$ elements with exactly $j$ cycles, counting fixed points. When $n>0$, the
first observation is always a record.

Sources:
- A. Rényi, *Théorie des éléments saillants d’une suite d’observations* (1962),
  [§4, pp. 10–11](https://www.numdam.org/item/ASCFM_1962__8_2_7_0.pdf#page=5),
  for the Stirling law and the permutation-cycle correspondence under a continuous CDF. The
  empty case here is $R_0=0$.
- C. Godrèche, S. N. Majumdar and G. Schehr, *Record statistics of a strongly correlated time
  series*, [§2.1, (11)–(12), p. 6](https://arxiv.org/pdf/1702.00586v1#page=6), for
  the finite law and its cycle interpretation in the continuous-density case. -/
public theorem upperRecord_count_stirling_cycle_law (hX : ∀ i, MeasurePreserving (X i) μ ν)
    (hi : iIndepFun X μ) (hc : Continuous (cdf ν)) (n j : ℕ) :
    let q := μ.real {ω | {i : Fin n | ω ∈ upperRecord X i.val}.ncard = j}
    q = (Nat.stirlingFirst n j : ℝ) / n.factorial ∧
    q = (Fintype.card {σ : Equiv.Perm (Fin n) //
      Multiset.card σ.cycleType + Fintype.card (Function.fixedPoints σ) = j} : ℝ) /
      Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  obtain ⟨hind, hp⟩ := iIndepSet_upperRecord_and_probability hX hi hc
  let f (i : Fin n) := i.rev.val
  have hf : Function.Injective f := Fin.val_injective.comp Fin.rev_injective
  have hR := (hind.precomp hf).measureReal_ncard_eq_poissonBinomialPMF
    (fun i ↦ measurableSet_upperRecord (fun k ↦ (hX k).measurable) (f i)) (fun i ↦ hp (f i)) j
  have he (ω : Ω) : {i : Fin n | ω ∈ upperRecord X (f i)}.ncard =
      {i : Fin n | ω ∈ upperRecord X i.val}.ncard :=
    Set.ncard_preimage_of_injective_subset_range Fin.rev_injective
      (s := {i : Fin n | ω ∈ upperRecord X i.val}) (by simp)
  change μ.real {ω | {i : Fin n | ω ∈ upperRecord X (f i)}.ncard = j} =
    poissonBinomialPMF (rates n) j at hR
  simp_rw [he] at hR
  rw [pmf_records] at hR
  exact ⟨hR, by simpa only [MetaMathlibExt.card_perm_cycleCount_eq_stirlingFirst,
    Fintype.card_perm, Fintype.card_fin] using hR⟩

/-- **Probability generating polynomial of the record count.**
Let $X_0,X_1,\dots$ be an infinite sequence of real random variables, mutually independent
and all with the same law, whose distribution function is continuous. For each natural number
$n$, let $R_n$ count the strict upper records among the first $n$ observations
$X_0,\dots,X_{n-1}$, including the first observation if $n>0$, so that $R_0=0$. For each
complex $z$, $\mathbb E[z^{R_n}]=\prod_{k=1}^n(1+(z - 1)/k)$, including the empty product
$1$ at $n=0$.

Sources:
- A. Rényi, *Théorie des éléments saillants d’une suite d’observations* (1962),
  [§4, (18)–(19), p. 11](https://www.numdam.org/item/ASCFM_1962__8_2_7_0.pdf#page=6),
  for the generating polynomial under a continuous CDF. Here it is evaluated at any complex
  argument; the empty sample has generating polynomial $1$.
- C. Godrèche, S. N. Majumdar and G. Schehr, *Record statistics of a strongly correlated time
  series*, [§2.1, (10), p. 6](https://arxiv.org/pdf/1702.00586v1#page=6), for
  the normalized rising factorial in the continuous-density case. -/
public theorem upperRecord_count_pgf (hX : ∀ i, MeasurePreserving (X i) μ ν)
    (hi : iIndepFun X μ) (hc : Continuous (cdf ν)) (n : ℕ) (z : ℂ) :
    (∫ ω, z ^ {i : Fin n | ω ∈ upperRecord X i.val}.ncard ∂μ) =
      ∏ i ∈ range n, (1 + (z - 1) / ((i : ℂ) + 1)) := by
  classical
  have := hi.isProbabilityMeasure
  obtain ⟨hind, hp⟩ := iIndepSet_upperRecord_and_probability hX hi hc
  let A (i : Fin n) := upperRecord X i.val
  have hA (i : Fin n) : MeasurableSet (A i) :=
    measurableSet_upperRecord (fun k ↦ (hX k).measurable) _
  let B (i : Fin n) := (A i).indicator (1 : Ω → ℕ)
  let F (i : Fin n) (ω : Ω) := z ^ B i ω
  have hiB : iIndepFun B μ := (hind.precomp Fin.val_injective).iIndepFun_indicator
  have hiF : iIndepFun F μ := hiB.comp (fun _ k ↦ z ^ k) (fun _ ↦ measurable_of_countable _)
  have hF (i : Fin n) : Measurable (F i) :=
    (measurable_of_countable (fun k : ℕ ↦ z ^ k)).comp (measurable_const.indicator (hA i))
  have hfactor (i : Fin n) : ∫ ω, F i ω ∂μ = 1 + (z - 1) / ((i.val : ℂ) + 1) := by
    have he : F i = fun ω ↦ 1 + (A i).indicator (fun _ ↦ z - 1) ω := by
      funext ω; by_cases hw : ω ∈ A i <;> simp [F, B, hw]
    rw [he, integral_add (integrable_const _) ((integrable_const _).indicator (hA i)),
      integral_const, integral_indicator_const _ (hA i), probReal_univ, one_smul, Complex.real_smul]
    dsimp only [A]; rw [hp]; push_cast; ring
  simp_rw [ncard_eq_sum_indicator (E := fun i : Fin n ↦ upperRecord X i.val),
    ← Finset.prod_pow_eq_pow_sum]
  rw [hiF.integral_fun_prod_eq_prod_integral (fun i ↦ (hF i).aestronglyMeasurable)]
  simp only [hfactor]; exact (Fin.prod_univ_eq_prod_range (fun i ↦ 1 + (z - 1) / ((i : ℂ) + 1)) n)

private lemma variance_scale : Tendsto (fun n : ℕ ↦
    ((harmonic n : ℝ) - ∑ k ∈ range n, rate k ^ 2) / Real.log n) atTop (𝓝 1) := by
  have hs := (summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv (p := 2)).2 (by decide))
  have hsum : Summable (fun k : ℕ ↦ rate k ^ 2) := by
    simpa only [rate, Nat.cast_add, Nat.cast_one, inv_pow] using hs
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := ((Real.tendsto_harmonic_sub_log.sub hsum.hasSum.tendsto_sum_nat).div_atTop hlog).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [hlog.eventually_gt_atTop 0] with n hn
  change 0 < Real.log (n : ℝ) at hn
  dsimp; field_simp [hn.ne']; ring

/-- **Gaussian fluctuations of the upper-record count.**
Let $R_n$ count the strict upper records in the first $n$ independent real observations with
a common continuous CDF. Then $(R_n-\log n)/\sqrt{\log n}$ converges in distribution to
the standard Gaussian. This is weak convergence, not a pointwise approximation of the masses.

Sources:
- A. Rényi, *Théorie des éléments saillants d’une suite d’observations* (1962),
  [Theorem 2′, (4′), p. 8](https://www.numdam.org/item/ASCFM_1962__8_2_7_0.pdf#page=3),
  for this weak limit under a continuous CDF. Lemma 1 on the same page gives the independent
  record indicators with success probabilities $1/k$.
- C. Godrèche, S. N. Majumdar and G. Schehr, *Record statistics of a strongly correlated time
  series*, [§2.1, (13), p. 6](https://arxiv.org/pdf/1702.00586v1#page=6), for
  the corresponding Gaussian approximation for the central masses in the continuous-density case. -/
public theorem upperRecord_count_central_limit [IsProbabilityMeasure μ]
    (hX : ∀ i, MeasurePreserving (X i) μ ν) (hi : iIndepFun X μ) (hc : Continuous (cdf ν)) :
    TendstoInDistribution (fun n : ℕ ↦ fun ω ↦
      (({i : Fin n | ω ∈ upperRecord X i.val}.ncard : ℝ) - Real.log n) / Real.sqrt (Real.log n))
      atTop id (fun _ ↦ μ) (gaussianReal 0 1) := by
  classical
  obtain ⟨hind, hp⟩ := iIndepSet_upperRecord_and_probability hX hi hc
  let I (k : ℕ) := (upperRecord X k).indicator (1 : Ω → ℝ)
  let d (n : ℕ) := Real.sqrt (Real.log n)
  let Z (n k : ℕ) (ω : Ω) := (I k ω - rate k) / d n
  let S (n : ℕ) (ω : Ω) := ∑ k ∈ range n, Z n k ω
  have hA := measurableSet_upperRecord fun k ↦ (hX k).measurable
  have hI (k) : Measurable (I k) := measurable_const.indicator (hA k)
  have hZ (n k) : Measurable (Z n k) := ((hI k).sub measurable_const).div_const _
  have hSm (n) : Measurable (S n) := Finset.measurable_sum _ fun k _ ↦ hZ n k
  have h₂ (k) : MemLp (I k) 2 μ := memLp_indicator_one (hA k)
  have hm (k) : ∫ ω, I k ω ∂μ = rate k := (integral_indicator_one (hA k)).trans (hp k)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto d atTop atTop := Real.tendsto_sqrt_atTop.comp hlog
  have he (n) : ∑ k ∈ range n, rate k = (harmonic n : ℝ) := by simp [rate, harmonic]
  have hiI : iIndepFun I μ := hind.iIndepFun_indicator
  have std : TendstoInDistribution S atTop id (fun _ ↦ μ) (gaussianReal 0 1) := by
    refine ⟨fun n ↦ (hSm n).aemeasurable, measurable_id.aemeasurable, ?_⟩
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
    intro g
    have hl := lindeberg_feller_clt_triangular (μ := μ) Z ?_ (fun n k _ ↦ hZ n k) ?_ ?_
      1 zero_lt_one ?_ ?_ g
    · have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg _⟩ : NNReal) = 1 := by ext; norm_num
      rw [hv] at hl
      change Tendsto (fun n ↦ ∫ x, g x ∂(μ.map (S n))) atTop
        (𝓝 (∫ x, g x ∂((gaussianReal 0 1).map id)))
      rw [Measure.map_id]; exact hl
    · intro n
      have hall : iIndepFun (Z n) μ :=
        hiI.comp (fun k (x : ℝ) ↦ (x - rate k) / d n) (fun k ↦ by fun_prop)
      exact hall.precomp (g := fun k : ↥(range n) ↦ k.val) Subtype.val_injective
    · intro n k _; dsimp only [Z]; rw [integral_div, integral_sub ((h₂ k).integrable (by simp))
        (integrable_const _), hm, integral_const]; simp
    · intro n k _; simp only [Z, div_pow]
      exact ((h₂ k).sub (memLp_const _)).integrable_sq.div_const _
    · have q (n k) : (∫ ω, Z n k ω ^ 2 ∂μ) = variance (I k) μ / (d n) ^ 2 := by
        simp only [Z, div_pow, integral_div, variance_eq_integral (hI k).aemeasurable, hm]
      have hv (n) : ∑ k ∈ range n, variance (I k) μ =
          (harmonic n : ℝ) - ∑ k ∈ range n, rate k ^ 2 := by
        have h := (upperRecord_count_moments hX hi hc n).2
        rw [partialSumIndicators_eq, IndepFun.variance_sum (fun k _ ↦ h₂ k)
          (fun i _ j _ hij ↦ hiI.indepFun hij)] at h
        exact h
      simpa only [q, ← Finset.sum_div, hv, d, Real.sq_sqrt (Real.log_natCast_nonneg _), one_pow]
        using variance_scale
    · intro ε hε; apply tendsto_const_nhds.congr'
      filter_upwards [hd.eventually_gt_atTop (1 / ε)] with n hn
      have hn' : 0 < d n := (one_div_pos.2 hε).trans hn
      have hbound (k) (ω : Ω) : |Z n k ω| ≤ ε := by
        have hp₀ : 0 ≤ rate k := by dsimp [rate]; positivity
        have hp₁ : rate k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hb : |I k ω - rate k| ≤ 1 := by
          rw [abs_le]; by_cases hw : ω ∈ upperRecord X k <;>
            simp only [I, Set.indicator_apply, hw, ite_true, ite_false, Pi.one_apply] <;>
            constructor <;> linarith
        dsimp only [Z]; rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
        exact hb.trans (by linarith [(div_lt_iff₀ hε).1 hn])
      change 0 = _; symm; apply Finset.sum_eq_zero; intro k _
      have he' : {ω | ε < |Z n k ω|} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ω ↦
        (hbound k ω).not_gt
      simp [he']
  let a (n : ℕ) := ((harmonic n : ℝ) - Real.log n) / d n
  have ha : TendstoInMeasure μ (fun n _ ↦ a n) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (ae_of_all _ fun _ ↦ Real.tendsto_harmonic_sub_log.div_atTop hd)
  apply (std.add_of_tendstoInMeasure_const ha (fun _ ↦ aemeasurable_const)).congr
  · intro n; exact ae_of_all _ fun ω ↦ by
      change (∑ k ∈ range n, (I k ω - rate k) / d n) + a n = _
      rw [← Finset.sum_div, Finset.sum_sub_distrib, he]
      have hcount : ({i : Fin n | ω ∈ upperRecord X i.val}.ncard : ℝ) = ∑ k ∈ range n, I k ω := by
        rw [ncard_eq_sum_indicator (E := fun i : Fin n ↦ upperRecord X i.val), Nat.cast_sum,
          ← Fin.sum_univ_eq_sum_range (fun k ↦ I k ω)]
        apply Finset.sum_congr rfl; intro i _
        by_cases hw : ω ∈ upperRecord X i.val <;> simp [I, hw]
      dsimp only; rw [hcount]; dsimp only [a, d]; ring
  · exact ae_of_all _ fun y ↦ add_zero y

end ProbabilityTheory
