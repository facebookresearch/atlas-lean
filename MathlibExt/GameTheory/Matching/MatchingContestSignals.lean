/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.MatchingContest
public import MathlibExt.Probability.Distributions.BetaOrderStatistic
public import MathlibExt.Probability.Statistics.Nonparametric.RankFreeness
public import MathlibExt.Probability.Distributions.BinomialEventCount
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.LeftRightLim

/-!
# The signalling functions of the matching contest

In a matching contest (`matchingContest`), write `f_(i,m)` for the density of the `i`-th lowest
of `m` independent draws from the men's distribution `F` (`orderStatDensity`), `E Y_(i,n)` for
the expected `i`-th lowest of `n` draws from the women's distribution `G`
(`expectedOrderStat`), and `β` for the men's signalling function of Hoppe, Moldovanu and Sela
(`signal`). This file proves that `β` and the women's function `γ` are strictly increasing, and
that `β(x) = x Q(x) - ∫_0^x Q`, where `Q(z)` is the expected partner attribute of a man who
behaves as type `z` (`expectedPartner`).

## Main results

* `signal_strictMonoOn`: for `n ≥ 2`, `f_(i,m)` is the density of the `i`-th lowest of `m` draws,
  the expected order statistics are strictly increasing, `C(n - 1, i - 1) F(z)^(i - 1)
  (1 - F(z))^(n - i)` is the probability that `i - 1` of `n - 1` draws are below `z`, `β` and `γ`
  are strictly increasing, and `β(x) = x Q(x) - ∫_0^x Q` (and likewise for `γ`).

## Implementation notes

Order statistics are main's `orderStatistic`, through `Tuple.sort`. Their distribution
functions are main's binomial upper tails (`measureReal_orderStatistic_le`), whose derivative
(`hasDerivAt_binomTail`) gives the densities; ties have probability zero
(`ae_injective_of_nonatomic`), which makes the expected order statistics strictly increasing; and
the rank probabilities are main's binomial mass of a number of independent events
(`iIndepSet.measureReal_ncard_eq`). The integrand of `β` is `s` times
`∑_{i=1}^{n-1} f_(i,n-1)(s) (E Y_(i+1,n) - E Y_(i,n))`, positive inside the support, and it is
`s Q'(s)`, so integrating by parts gives the identity.

## References

* H. C. Hoppe, B. Moldovanu and A. Sela, *The theory of assortative matching based on costly
  signals*, Review of Economic Studies 76 (2009), 253–281, Section 3.1 and Appendix B.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.MatchingContest

open MeasureTheory ProbabilityTheory Finset Filter Topology
open MathlibExt.Probability.Statistics.Measurement
open scoped ENNReal

/-! ### Definitions -/

-- The expected `i`-th lowest of `m` independent draws from `μ`, for `1 ≤ i ≤ m`, and `0` for
-- other `i`.
noncomputable def expectedOrderStat (μ : Measure ℝ) (m i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ m then
    ∫ x, orderStatistic x (⟨i - 1, by omega⟩ : Fin m) ∂(Measure.pi fun _ : Fin m => μ)
  else 0

-- The density `f_(i,m)(x) = m C(m - 1, i - 1) F(x)^(i - 1) (1 - F(x))^(m - i) f(x)` of the
-- `i`-th lowest of `m` draws from a distribution with distribution function `F` and density `f`,
-- with `f_(0,m) = 0`.
noncomputable def orderStatDensity (F f : ℝ → ℝ) (m i : ℕ) (x : ℝ) : ℝ :=
  if i = 0 then 0 else
    m * ((m - 1).choose (i - 1) : ℝ) * F x ^ (i - 1) * (1 - F x) ^ (m - i) * f x

-- The signalling function of Hoppe, Moldovanu and Sela for a side with distribution function `F`
-- and density `f`, facing `n` agents of the other side with expected order statistics `e i`:
-- `∫_0^x s [∑_{i=1}^{n-1} (f_(i-1,n-1)(s) - f_(i,n-1)(s)) e i] ds + ∫_0^x s f_(n-1,n-1)(s) e n ds`.
noncomputable def signal (F f : ℝ → ℝ) (e : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..x, s * ∑ i ∈ Icc 1 (n - 1),
      (orderStatDensity F f (n - 1) (i - 1) s - orderStatDensity F f (n - 1) i s) * e i) +
    ∫ s in (0 : ℝ)..x, s * orderStatDensity F f (n - 1) (n - 1) s * e n

-- The probability `C(n - 1, i - 1) p^(i - 1) (1 - p)^(n - i)` that exactly `i - 1` of `n - 1`
-- competitors are lower, each with probability `p`.
noncomputable def rankProb (n i : ℕ) (p : ℝ) : ℝ :=
  ((n - 1).choose (i - 1) : ℝ) * p ^ (i - 1) * (1 - p) ^ (n - i)

-- The expected partner attribute `∑_{i=1}^n rankProb n i (F z) * e i` of an agent who behaves
-- as type `z` when the other side's expected order statistics are `e i`.
noncomputable def expectedPartner (F : ℝ → ℝ) (e : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Icc 1 n, rankProb n i (F z) * e i

/-! ### Order statistics -/

section OrderStatistics

variable {m : ℕ}

-- The weak-count criterion for `orderStatistic` (main's is private).
private theorem orderStatistic_le_iff' (x : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    orderStatistic x i ≤ t ↔ (i : ℕ) + 1 ≤ (univ.filter fun j => x j ≤ t).card := by
  have hcard : (univ.filter fun j => x j ≤ t).card =
      (univ.filter fun j => orderStatistic x j ≤ t).card :=
    card_equiv (Tuple.sort x).symm fun _ => by
      simp only [mem_filter, mem_univ, true_and]
      simp only [orderStatistic, Equiv.apply_symm_apply]
  rw [hcard, Nat.succ_le_iff]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_orderStatistic x)).symm

-- Order statistics are measurable (main's proof is private).
private theorem measurable_orderStatistic' (i : Fin m) :
    Measurable fun x : Fin m → ℝ => orderStatistic x i := by
  refine measurable_of_Iic fun t => ?_
  have hm : Measurable fun x : Fin m → ℝ => (univ.filter fun j => x j ≤ t).card := by
    simp_rw [card_filter]
    exact Finset.measurable_sum _ fun j _ =>
      Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
        measurable_const measurable_const
  have hset : (fun x : Fin m → ℝ => orderStatistic x i) ⁻¹' Set.Iic t =
      (fun x : Fin m → ℝ => (univ.filter fun j => x j ≤ t).card) ⁻¹' Set.Ici ((i : ℕ) + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, orderStatistic_le_iff']
  rw [hset]
  exact hm measurableSet_Ici

private theorem abs_orderStatistic_le (x : Fin m → ℝ) (i : Fin m) :
    |orderStatistic x i| ≤ ∑ j, |x j| :=
  single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ (Tuple.sort x i))

-- The coordinates of a product of copies of a probability measure are independent.
private theorem iIndepFun_coord (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    iIndepFun (fun (j : Fin m) (y : Fin m → ℝ) => y j) (Measure.pi fun _ => μ) :=
  iIndepFun_pi (X := fun _ => (id : ℝ → ℝ)) fun _ => aemeasurable_id

private theorem measureReal_coord (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : Fin m)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (Measure.pi fun _ : Fin m => μ).real {y | y j ∈ s} = μ.real s := by
  rw [measureReal_def, measureReal_def,
    ← (measurePreserving_eval (fun _ : Fin m => μ) j).measure_preimage hs.nullMeasurableSet]
  rfl

private theorem integrable_orderStatistic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) (i : Fin m) :
    Integrable (fun x : Fin m → ℝ => orderStatistic x i) (Measure.pi fun _ => μ) := by
  have hcoord : ∀ j : Fin m, Integrable (fun x : Fin m → ℝ => |x j|) (Measure.pi fun _ => μ) :=
    fun j => ((measurePreserving_eval (fun _ : Fin m => μ) j).integrable_comp
      hμ.abs.aestronglyMeasurable).2 hμ.abs
  refine Integrable.mono' (integrable_finsetSum univ fun j _ => hcoord j)
    (measurable_orderStatistic' i).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_orderStatistic_le x i

end OrderStatistics

/-! ### One side's distribution -/

-- The properties of one side's attribute distribution that an admissible contest guarantees.
private structure Side (F : StieltjesFunction ℝ) (f : ℝ → ℝ) (τ : ℝ≥0∞) : Prop where
  dist : IsDistributionFunction F
  zero : F 0 = 0
  null : F.measure {x | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}ᶜ = 0
  atom_zero : F.measure {0} = 0
  atom_top : ∀ t : ℝ, ENNReal.ofReal t = τ → F.measure {t} = 0
  cont : ContinuousOn f {x | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ}
  pos : ∀ x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < τ}, 0 < f x
  deriv : ∀ x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < τ}, HasDerivAt F (f x) x
  integrable : Integrable (fun x => x) F.measure

-- The open interval between two points of the support lies in the interior.
private theorem Ioo_subset_interior {τ : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a ∧ ENNReal.ofReal a ≤ τ)
    (hb : 0 ≤ b ∧ ENNReal.ofReal b ≤ τ) :
    Set.Ioo a b ⊆ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < τ} := fun _ hs =>
  ⟨ha.1.trans_lt hs.1, lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (ha.1.trans_lt (hs.1.trans hs.2))).2 hs.2) hb.2⟩

-- The closed interval between two points of the support lies in the support.
private theorem uIcc_subset_support {τ : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a ∧ ENNReal.ofReal a ≤ τ)
    (hb : 0 ≤ b ∧ ENNReal.ofReal b ≤ τ) :
    Set.uIcc a b ⊆ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} := by
  intro s hs
  rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨ha.1.trans h1, (ENNReal.ofReal_le_ofReal h2).trans hb.2⟩
  · exact ⟨hb.1.trans h1, (ENNReal.ofReal_le_ofReal h2).trans ha.2⟩

namespace Side

variable {F : StieltjesFunction ℝ} {f : ℝ → ℝ} {τ : ℝ≥0∞}

-- The distribution has no atoms.
private theorem measure_singleton (h : Side F f τ) (x : ℝ) : F.measure {x} = 0 := by
  by_cases hx : 0 ≤ x ∧ ENNReal.ofReal x ≤ τ
  · rcases hx.1.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact h.atom_zero
    · rcases hx.2.lt_or_eq with hlt | heq
      · have hc : ContinuousAt F x := (h.deriv x ⟨hpos, hlt⟩).continuousAt
        rw [StieltjesFunction.measure_singleton,
          leftLim_eq_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds), sub_self,
          ENNReal.ofReal_zero]
      · exact h.atom_top x heq
  · exact measure_mono_null (Set.singleton_subset_iff.2 hx) h.null

private theorem continuous (h : Side F f τ) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [F.mono.continuousAt_iff_leftLim_eq_rightLim, F.rightLim_eq]
  have h1 := h.measure_singleton x
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at h1
  exact le_antisymm (F.mono.leftLim_le le_rfl) h1

private theorem isProbabilityMeasure (h : Side F f τ) : IsProbabilityMeasure F.measure :=
  F.isProbabilityMeasure h.dist.tendsto_atBot h.dist.tendsto_atTop

private theorem measureReal_Iic (h : Side F f τ) (x : ℝ) : F.measure.real (Set.Iic x) = F x := by
  rw [measureReal_def, F.measure_Iic h.dist.tendsto_atBot, sub_zero,
    ENNReal.toReal_ofReal (h.dist.nonneg x)]

private theorem measureReal_Iio (h : Side F f τ) (x : ℝ) : F.measure.real (Set.Iio x) = F x := by
  rw [measureReal_def, F.measure_Iio h.dist.tendsto_atBot,
    leftLim_eq_of_tendsto (h.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
    sub_zero, ENNReal.toReal_ofReal (h.dist.nonneg x)]

private theorem strictMonoOn_Icc (h : Side F f τ) {a b : ℝ} (ha : 0 ≤ a ∧ ENNReal.ofReal a ≤ τ)
    (hb : 0 ≤ b ∧ ENNReal.ofReal b ≤ τ) : StrictMonoOn F (Set.Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) h.continuous.continuousOn fun y hy => by
    rw [interior_Icc] at hy
    have hy' := Ioo_subset_interior ha hb hy
    rw [(h.deriv y hy').deriv]
    exact h.pos y hy'

private theorem pos_of_mem (h : Side F f τ) {x : ℝ} (hx : 0 < x ∧ ENNReal.ofReal x < τ) :
    0 < F x := by
  have h0 : (0 : ℝ) ≤ 0 ∧ ENNReal.ofReal 0 ≤ τ := ⟨le_rfl, by simp⟩
  have := h.strictMonoOn_Icc h0 ⟨hx.1.le, hx.2.le⟩ ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1
  rwa [h.zero] at this

private theorem lt_one_of_mem (h : Side F f τ) {x : ℝ} (hx : 0 < x ∧ ENNReal.ofReal x < τ) :
    F x < 1 := by
  obtain ⟨c, hxc, hcτ⟩ := exists_between hx.2
  have hc : c ≠ ⊤ := ne_top_of_lt hcτ
  have hyc : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc
  have hxy : x < c.toReal := by
    rw [← hyc] at hxc
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.1.le).1 hxc
  have hy : 0 ≤ c.toReal ∧ ENNReal.ofReal c.toReal ≤ τ :=
    ⟨(hx.1.trans hxy).le, by rw [hyc]; exact hcτ.le⟩
  calc F x < F c.toReal :=
        h.strictMonoOn_Icc ⟨hx.1.le, hx.2.le⟩ hy ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy
    _ ≤ 1 := h.dist.le_one _

private theorem continuousOn_orderStatDensity (h : Side F f τ) (m i : ℕ) :
    ContinuousOn (orderStatDensity F f m i) {x | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} := by
  have hF := h.continuous
  have hf := h.cont
  change ContinuousOn (fun x => orderStatDensity F f m i x) _
  by_cases hi : i = 0
  · simp only [orderStatDensity, hi, ↓reduceIte]
    exact continuousOn_const
  · simp only [orderStatDensity, hi, ↓reduceIte]
    exact (((continuousOn_const.mul (hF.continuousOn.pow _)).mul
      ((continuousOn_const.sub hF.continuousOn).pow _)).mul hf)

private theorem orderStatDensity_pos (h : Side F f τ) {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m)
    {x : ℝ} (hx : 0 < x ∧ ENNReal.ofReal x < τ) : 0 < orderStatDensity F f m i x := by
  have hF0 := h.pos_of_mem hx
  have hF1 : 0 < 1 - F x := by linarith [h.lt_one_of_mem hx]
  have hc : 0 < ((m - 1).choose (i - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [orderStatDensity, ite_eq_right (by omega)]
  exact mul_pos (mul_pos (mul_pos (mul_pos hm hc) (pow_pos hF0 _)) (pow_pos hF1 _)) (h.pos x hx)

-- The distribution function of the `(i + 1)`-th lowest of `m` draws is `binomTail m (i + 1) ∘ F`.
private theorem measureReal_orderStatistic_le' (h : Side F f τ) {m : ℕ} (i : Fin m) (t : ℝ) :
    (Measure.pi fun _ : Fin m => F.measure).real {y | orderStatistic y i ≤ t} =
      binomTail m ((i : ℕ) + 1) (F t) := by
  have := h.isProbabilityMeasure
  exact measureReal_orderStatistic_le (X := fun (j : Fin m) (y : Fin m → ℝ) => y j)
    (fun j => measurable_pi_apply j)
    (iIndepFun_coord _ m) (fun j => by
      rw [show {y : Fin m → ℝ | y j ≤ t} = {y | y j ∈ Set.Iic t} from rfl,
        measureReal_coord _ j measurableSet_Iic]
      exact h.measureReal_Iic t) i

-- `d/dz binomTail m k (F z) = f_(k,m)(z)` inside the support, for `k ≤ m + 1`.
private theorem hasDerivAt_binomTail_comp (h : Side F f τ) {m k : ℕ} (hk : k ≤ m + 1) {z : ℝ}
    (hz : 0 < z ∧ ENNReal.ofReal z < τ) :
    HasDerivAt (fun t => binomTail m k (F t)) (orderStatDensity F f m k z) z := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [binomTail_zero, orderStatDensity, ↓reduceIte]
    exact hasDerivAt_const z 1
  rcases (Nat.lt_or_ge k (m + 1)) with hkm | hkm
  · have hd := (hasDerivAt_binomTail (n := m) hk1 (by omega) (F z)).comp z (h.deriv z hz)
    refine hd.congr_deriv ?_
    rw [orderStatDensity, ite_eq_right (by omega)]
  · have hk' : k = m + 1 := le_antisymm hk hkm
    subst hk'
    have h0 : orderStatDensity F f m (m + 1) z = 0 := by
      rw [orderStatDensity, ite_eq_right (by omega)]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · simp [hm]
      · rw [Nat.choose_eq_zero_of_lt (by omega : m - 1 < m + 1 - 1)]
        simp
    rw [h0]
    simp only [binomTail_of_lt (Nat.lt_succ_self m)]
    exact hasDerivAt_const z 0

end Side

/-! ### Rank probabilities and the expected partner -/

private theorem binomTail_sub_succ {m k : ℕ} (hk : k ≤ m) (p : ℝ) :
    binomTail m k p - binomTail m (k + 1) p = (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) := by
  rw [binomTail, binomTail, ← insert_Icc_add_one_left_eq_Icc hk,
    sum_insert (by simp), add_sub_cancel_right]

private theorem rankProb_eq {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (p : ℝ) :
    rankProb n i p = binomTail (n - 1) (i - 1) p - binomTail (n - 1) i p := by
  rw [show binomTail (n - 1) i p = binomTail (n - 1) (i - 1 + 1) p by rw [Nat.sub_add_cancel hi],
    binomTail_sub_succ (by omega), rankProb, show n - 1 - (i - 1) = n - i by omega]

-- Summation by parts: with `a 0 = 0`,
-- `∑_{i=1}^{M+1} (a (i - 1) - a i) e i + a (M + 1) e (M + 2)
--   = ∑_{i=1}^{M+1} a i (e (i + 1) - e i)`.
private theorem sum_by_parts (a e : ℕ → ℝ) (ha : a 0 = 0) : ∀ M : ℕ,
    (∑ i ∈ Icc 1 (M + 1), (a (i - 1) - a i) * e i) + a (M + 1) * e (M + 2) =
      ∑ i ∈ Icc 1 (M + 1), a i * (e (i + 1) - e i)
  | 0 => by simp [ha]; ring
  | M + 1 => by
    have ih := sum_by_parts a e ha M
    rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1 + 1), sum_Icc_succ_top (by omega : 1 ≤ M + 1 + 1),
      show M + 1 + 1 - 1 = M + 1 by omega, show M + 1 + 2 = M + 1 + 1 + 1 by omega]
    linear_combination ih

-- The integrand bracket of `signal`: the marginal expected partner attribute at `s`.
private noncomputable def bracket (F f : ℝ → ℝ) (e : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (∑ i ∈ Icc 1 (n - 1),
      (orderStatDensity F f (n - 1) (i - 1) s - orderStatDensity F f (n - 1) i s) * e i) +
    orderStatDensity F f (n - 1) (n - 1) s * e n

private theorem bracket_eq_sum (F f : ℝ → ℝ) (e : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    bracket F f e n s = ∑ i ∈ Icc 1 (n - 1),
      orderStatDensity F f (n - 1) i s * (e (i + 1) - e i) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have := sum_by_parts (fun i => orderStatDensity F f (N + 1) i s) e
    (by simp [orderStatDensity]) N
  simpa only [bracket, show N + 2 - 1 = N + 1 by omega] using this

namespace Side

variable {F : StieltjesFunction ℝ} {f : ℝ → ℝ} {τ : ℝ≥0∞}

private theorem bracket_pos (h : Side F f τ) {e : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (he : ∀ i, 1 ≤ i → i < n → e i < e (i + 1)) {s : ℝ} (hs : 0 < s ∧ ENNReal.ofReal s < τ) :
    0 < bracket F f e n s := by
  rw [bracket_eq_sum F f e hn]
  refine sum_pos (fun i hi => ?_) ⟨1, by simp; omega⟩
  obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
  exact mul_pos (h.orderStatDensity_pos hi1 hi2 hs) (sub_pos.2 (he i hi1 (by omega)))

private theorem continuousOn_bracket (h : Side F f τ) (e : ℕ → ℝ) (n : ℕ) :
    ContinuousOn (bracket F f e n) {x | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} := by
  have hd := h.continuousOn_orderStatDensity
  refine (continuousOn_finsetSum _ fun i _ => ((hd _ _).sub (hd _ _)).mul continuousOn_const).add
    ((hd _ _).mul continuousOn_const)

private theorem signal_eq_integral (h : Side F f τ) (e : ℕ → ℝ) (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x ∧ ENNReal.ofReal x ≤ τ) :
    signal F f e n x = ∫ s in (0 : ℝ)..x, s * bracket F f e n s := by
  have h0 : (0 : ℝ) ≤ 0 ∧ ENNReal.ofReal 0 ≤ τ := ⟨le_rfl, by simp⟩
  have hsub := uIcc_subset_support h0 hx
  have hd := h.continuousOn_orderStatDensity
  have hc1 : ContinuousOn (fun s => s * ∑ i ∈ Icc 1 (n - 1),
      (orderStatDensity F f (n - 1) (i - 1) s - orderStatDensity F f (n - 1) i s) * e i)
      (Set.uIcc 0 x) :=
    (continuousOn_id.mul (continuousOn_finsetSum _ fun i _ =>
      ((hd _ _).sub (hd _ _)).mul continuousOn_const)).mono hsub
  have hc2 : ContinuousOn (fun s => s * orderStatDensity F f (n - 1) (n - 1) s * e n)
      (Set.uIcc 0 x) :=
    ((continuousOn_id.mul (hd _ _)).mul continuousOn_const).mono hsub
  rw [signal, ← intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
  congr 1
  ext s
  simp only [bracket]
  ring

private theorem intervalIntegrable_integrand (h : Side F f τ) (e : ℕ → ℝ) (n : ℕ) {a b : ℝ}
    (ha : 0 ≤ a ∧ ENNReal.ofReal a ≤ τ) (hb : 0 ≤ b ∧ ENNReal.ofReal b ≤ τ) :
    IntervalIntegrable (fun s => s * bracket F f e n s) volume a b :=
  ((continuousOn_id.mul (h.continuousOn_bracket e n)).mono
    (uIcc_subset_support ha hb)).intervalIntegrable

private theorem signal_strictMonoOn (h : Side F f τ) {e : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (he : ∀ i, 1 ≤ i → i < n → e i < e (i + 1)) :
    StrictMonoOn (signal F f e n) {x | 0 ≤ x ∧ ENNReal.ofReal x ≤ τ} := by
  intro x hx y hy hxy
  have h0 : (0 : ℝ) ≤ 0 ∧ ENNReal.ofReal 0 ≤ τ := ⟨le_rfl, by simp⟩
  rw [h.signal_eq_integral e n hx, h.signal_eq_integral e n hy, ← sub_pos,
    intervalIntegral.integral_interval_sub_left (h.intervalIntegrable_integrand e n h0 hy)
      (h.intervalIntegrable_integrand e n h0 hx)]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (h.intervalIntegrable_integrand e n hx hy) (fun s hs => ?_) hxy
  have hs' := Ioo_subset_interior hx hy hs
  exact mul_pos hs'.1 (h.bracket_pos hn he hs')

private theorem continuous_expectedPartner (h : Side F f τ) (e : ℕ → ℝ) (n : ℕ) :
    Continuous (expectedPartner F e n) := by
  have hF := h.continuous
  unfold expectedPartner rankProb
  fun_prop

private theorem hasDerivAt_expectedPartner (h : Side F f τ) (e : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n)
    {z : ℝ} (hz : 0 < z ∧ ENNReal.ofReal z < τ) :
    HasDerivAt (expectedPartner F e n) (bracket F f e n z) z := by
  have hterm : ∀ i ∈ Icc 1 n, HasDerivAt (fun t => rankProb n i (F t) * e i)
      ((orderStatDensity F f (n - 1) (i - 1) z - orderStatDensity F f (n - 1) i z) * e i) z := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
    have hsub := (h.hasDerivAt_binomTail_comp (m := n - 1) (k := i - 1) (by omega) hz).sub
      (h.hasDerivAt_binomTail_comp (m := n - 1) (k := i) (by omega) hz)
    refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).mul_const (e i)
    exact rankProb_eq hi1 hi2 _
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hzero : orderStatDensity F f N (N + 1) z = 0 := by
    rw [orderStatDensity, ite_eq_right (by omega),
      Nat.choose_eq_zero_of_lt (by omega : N - 1 < N + 1 - 1)]
    simp
  rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), bracket, show N + 1 - 1 = N by omega, hzero]
  ring

-- `β(x) = x Q(x) - ∫_0^x Q` on the support.
private theorem signal_eq_sub (h : Side F f τ) (e : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : 0 ≤ x ∧ ENNReal.ofReal x ≤ τ) :
    signal F f e n x =
      x * expectedPartner F e n x - ∫ s in (0 : ℝ)..x, expectedPartner F e n s := by
  have h0 : (0 : ℝ) ≤ 0 ∧ ENNReal.ofReal 0 ≤ τ := ⟨le_rfl, by simp⟩
  have hQ := h.continuous_expectedPartner e n
  have hprim : ∀ u, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, expectedPartner F e n s)
      (expectedPartner F e n u) u := fun u => (hQ.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hΦ : Continuous fun u => u * expectedPartner F e n u -
      ∫ s in (0 : ℝ)..u, expectedPartner F e n s :=
    (continuous_id.mul hQ).sub (continuous_iff_continuousAt.2 fun u => (hprim u).continuousAt)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hΦ.continuousOn
    (fun s hs => by
      have hs' := Ioo_subset_interior h0 hx hs
      have := ((hasDerivAt_id' s).mul (h.hasDerivAt_expectedPartner e hn hs')).sub (hprim s)
      refine this.congr_deriv ?_
      ring)
    (h.intervalIntegrable_integrand e n h0 hx)
  rw [h.signal_eq_integral e n hx, key]
  simp

-- The expected order statistics are strictly increasing.
private theorem expectedOrderStat_lt (h : Side F f τ) {m i : ℕ} (hi : 1 ≤ i) (him : i < m) :
    expectedOrderStat F.measure m i < expectedOrderStat F.measure m (i + 1) := by
  have := h.isProbabilityMeasure
  rw [expectedOrderStat, dite_eq_left ⟨hi, him.le⟩, expectedOrderStat, dite_eq_left ⟨by omega, him⟩]
  set j : Fin m := ⟨i - 1, by omega⟩ with hj
  set j' : Fin m := ⟨i + 1 - 1, by omega⟩ with hj'
  have hjj' : j < j' := by
    rw [Fin.lt_def, hj, hj']
    simp only
    omega
  have hint := integrable_orderStatistic F.measure h.integrable j
  have hint' := integrable_orderStatistic F.measure h.integrable j'
  rw [← sub_pos, ← integral_sub hint' hint]
  have hnn : 0 ≤ᵐ[Measure.pi fun _ : Fin m => F.measure]
      fun x => orderStatistic x j' - orderStatistic x j :=
    Eventually.of_forall fun x => sub_nonneg.2 (monotone_orderStatistic x hjj'.le)
  rw [integral_pos_iff_support_of_nonneg_ae hnn (hint'.sub hint)]
  have hinj : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => F.measure), Function.Injective x :=
    ae_injective_of_nonatomic (iIndepFun_coord F.measure m) F.measure
      (fun i => (measurePreserving_eval (fun _ : Fin m => F.measure) i).hasLaw)
      h.measure_singleton
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hnot := measure_eq_zero_iff_ae_notMem.1 h0
  have : (ae (Measure.pi fun _ : Fin m => F.measure)).NeBot :=
    ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨x, hxinj, hxs⟩ := (hinj.and hnot).exists
  apply hxs
  rw [Function.mem_support, sub_ne_zero]
  exact (((monotone_orderStatistic x).strictMono_of_injective
    (hxinj.comp (Tuple.sort x).injective)) hjj').ne'

-- The probability that exactly `i - 1` of `n - 1` draws lie below `z`.
private theorem measureReal_rank (h : Side F f τ) {n i : ℕ} (hi : 1 ≤ i) (z : ℝ) :
    (Measure.pi fun _ : Fin (n - 1) => F.measure).real {y | {j | y j < z}.ncard = i - 1} =
      rankProb n i (F z) := by
  have := h.isProbabilityMeasure
  have hE : ∀ j : Fin (n - 1), MeasurableSet {y : Fin (n - 1) → ℝ | y j < z} :=
    fun j => measurableSet_lt (measurable_pi_apply j) measurable_const
  have hS : iIndepSet (fun j : Fin (n - 1) => {y : Fin (n - 1) → ℝ | y j < z})
      (Measure.pi fun _ => F.measure) := by
    rw [iIndepSet_iff_meas_biInter hE]
    intro s
    exact (iIndepFun_coord F.measure (n - 1)).measure_inter_preimage_eq_mul s
      (sets := fun _ => Set.Iio z) (fun _ _ => measurableSet_Iio)
  have hp : ∀ j : Fin (n - 1),
      (Measure.pi fun _ : Fin (n - 1) => F.measure).real {y | y j < z} = F z := fun j => by
    rw [show {y : Fin (n - 1) → ℝ | y j < z} = {y | y j ∈ Set.Iio z} from rfl,
      measureReal_coord _ j measurableSet_Iio]
    exact h.measureReal_Iio z
  have := hS.measureReal_ncard_eq hE hp (i - 1)
  rw [rankProb, show n - i = n - 1 - (i - 1) by omega]
  exact this

-- The derivative of the distribution function of the `(i + 1)`-th lowest of `m` draws.
private theorem hasDerivAt_cdf_orderStatistic (h : Side F f τ) {m : ℕ} (i : Fin m) {x : ℝ}
    (hx : 0 < x ∧ ENNReal.ofReal x < τ) :
    HasDerivAt (fun t => (Measure.pi fun _ : Fin m => F.measure).real
      {y | orderStatistic y i ≤ t}) (orderStatDensity F f m ((i : ℕ) + 1) x) x := by
  have hfun : (fun t => (Measure.pi fun _ : Fin m => F.measure).real
      {y | orderStatistic y i ≤ t}) = fun t => binomTail m ((i : ℕ) + 1) (F t) :=
    funext fun t => h.measureReal_orderStatistic_le' i t
  rw [hfun]
  exact h.hasDerivAt_binomTail_comp (by have := i.isLt; omega) hx

end Side

/-! ### The theorem -/

-- The men's side of an admissible contest.
private theorem side_men (C : AdmissibleMatchingContest) : Side C.val.F C.val.f C.val.τF := by
  obtain ⟨-, -, hdF, -, hF0, -, hnF, -, haF, -, htF, -, hcf, -, hpf, -, hDF, -, hiF, -, -, -, -,
    -⟩ := C.2
  exact ⟨hdF, hF0, hnF, haF, htF, hcf, hpf, hDF, hiF⟩

-- The women's side of an admissible contest.
private theorem side_women (C : AdmissibleMatchingContest) : Side C.val.G C.val.g C.val.τG := by
  obtain ⟨-, -, -, hdG, -, hG0, -, hnG, -, haG, -, htG, -, hcg, -, hpg, -, hDG, -, -, hiG, -, -,
    -⟩ := C.2
  exact ⟨hdG, hG0, hnG, haG, htG, hcg, hpg, hDG, hiG⟩

/-- **The signalling functions of the matching contest are strictly increasing.** Consider a
matching contest whose men number `n ≥ 2` (the case of the separating equilibrium is `n = k`,
as many women). Write `f_(i,m)` for the density of the `i`-th lowest of `m` independent draws
from the men's distribution `F`, `f_(i,m)(x) = m C(m - 1, i - 1) F(x)^(i - 1) (1 - F(x))^(m - i)
f(x)` with `f_(0,m) = 0`, and `g_(i,m)` likewise for the women's distribution `G`, and write
`E X_(i,n)` and `E Y_(i,n)` for the expected `i`-th lowest of `n` draws from `F` and from `G`.
Let

`β(x) = ∫_0^x s [∑_{i=1}^{n-1} (f_(i-1,n-1)(s) - f_(i,n-1)(s)) E Y_(i,n)] ds
  + ∫_0^x s f_(n-1,n-1)(s) E Y_(n,n) ds`,

and let `γ` be `β` with the roles of men and women exchanged (`G`, `g` and `E X_(i,n)` in place
of `F`, `f` and `E Y_(i,n)`). Then:
1. `f_(i,m)` is the density of the `i`-th lowest of `m` draws from `F`: at every `x` in
   `(0, τ_F)` it is the derivative of the distribution function of that order statistic; and
   likewise `g_(i,m)` for `G` on `(0, τ_G)`;
2. `E X_(i,n) < E X_(i+1,n)` and `E Y_(i,n) < E Y_(i+1,n)` for `1 ≤ i < n`;
3. for `1 ≤ i` and every `z`, `C(n - 1, i - 1) F(z)^(i - 1) (1 - F(z))^(n - i)` is the
   probability that exactly `i - 1` of `n - 1` independent draws from `F` lie below `z`, and
   likewise for `G`;
4. `β` is strictly increasing on `[0, τ_F]`, and `γ` on `[0, τ_G]`;
5. `β(x) = x Q(x) - ∫_0^x Q(s) ds` for `x ∈ [0, τ_F]`, where
   `Q(z) = ∑_{i=1}^n C(n - 1, i - 1) F(z)^(i - 1) (1 - F(z))^(n - i) E Y_(i,n)`, and likewise
   for `γ` on `[0, τ_G]`, with `G` and `E X_(i,n)`.

Source's version: Proposition 1 is stated for `n ≥ k`, with the sum in `β` running from
`i = n - k + 1` and the women's function derived analogously, together with the claim that the
profile is a symmetric strictly separating equilibrium.

Source: H. C. Hoppe, B. Moldovanu and A. Sela, "The theory of assortative matching based on
costly signals", Review of Economic Studies 76 (2009), 253–281 (read in the copy of the
published article posted on Moldovanu's website): Section 2 (the density of an order statistic,
item 1), Section 3.1 (the probabilities `F_i^n(s)` of the ranks, item 3), Proposition 1 with
equation (1) (item 4) and Appendix B, the proof of Proposition 1 (the strict increase of `β`
and the integration by parts of item 5), for `k = n`; derived here: item 2, from the absence of
ties, where the source orders the order statistics stochastically (Theorem A3). -/
theorem signal_strictMonoOn (C : AdmissibleMatchingContest) (hn : 2 ≤ C.val.n) :
    (∀ (m : ℕ) (i : Fin m), ∀ x ∈ interiorF C.val,
      HasDerivAt (fun t => (Measure.pi fun _ : Fin m => C.val.F.measure).real
        {y | orderStatistic y i ≤ t}) (orderStatDensity C.val.F C.val.f m ((i : ℕ) + 1) x) x) ∧
    (∀ (m : ℕ) (i : Fin m), ∀ y ∈ interiorG C.val,
      HasDerivAt (fun t => (Measure.pi fun _ : Fin m => C.val.G.measure).real
        {w | orderStatistic w i ≤ t}) (orderStatDensity C.val.G C.val.g m ((i : ℕ) + 1) y) y) ∧
    (∀ i, 1 ≤ i → i < C.val.n → expectedOrderStat C.val.F.measure C.val.n i <
      expectedOrderStat C.val.F.measure C.val.n (i + 1)) ∧
    (∀ i, 1 ≤ i → i < C.val.n → expectedOrderStat C.val.G.measure C.val.n i <
      expectedOrderStat C.val.G.measure C.val.n (i + 1)) ∧
    (∀ i, 1 ≤ i → ∀ z : ℝ, (Measure.pi fun _ : Fin (C.val.n - 1) => C.val.F.measure).real
      {y | {j | y j < z}.ncard = i - 1} = rankProb C.val.n i (C.val.F z)) ∧
    (∀ i, 1 ≤ i → ∀ z : ℝ, (Measure.pi fun _ : Fin (C.val.n - 1) => C.val.G.measure).real
      {w | {j | w j < z}.ncard = i - 1} = rankProb C.val.n i (C.val.G z)) ∧
    StrictMonoOn (signal C.val.F C.val.f (expectedOrderStat C.val.G.measure C.val.n) C.val.n)
      (supportF C.val) ∧
    StrictMonoOn (signal C.val.G C.val.g (expectedOrderStat C.val.F.measure C.val.n) C.val.n)
      (supportG C.val) ∧
    (∀ x ∈ supportF C.val,
      signal C.val.F C.val.f (expectedOrderStat C.val.G.measure C.val.n) C.val.n x =
        x * expectedPartner C.val.F (expectedOrderStat C.val.G.measure C.val.n) C.val.n x -
          ∫ s in (0 : ℝ)..x,
            expectedPartner C.val.F (expectedOrderStat C.val.G.measure C.val.n) C.val.n s) ∧
    ∀ y ∈ supportG C.val,
      signal C.val.G C.val.g (expectedOrderStat C.val.F.measure C.val.n) C.val.n y =
        y * expectedPartner C.val.G (expectedOrderStat C.val.F.measure C.val.n) C.val.n y -
          ∫ s in (0 : ℝ)..y,
            expectedPartner C.val.G (expectedOrderStat C.val.F.measure C.val.n) C.val.n s := by
  have hM := side_men C
  have hW := side_women C
  refine ⟨fun m i x hx => hM.hasDerivAt_cdf_orderStatistic i hx,
    fun m i y hy => hW.hasDerivAt_cdf_orderStatistic i hy,
    fun i hi hin => hM.expectedOrderStat_lt hi hin, fun i hi hin => hW.expectedOrderStat_lt hi hin,
    fun i hi z => hM.measureReal_rank hi z, fun i hi z => hW.measureReal_rank hi z,
    hM.signal_strictMonoOn hn fun i hi hin => hW.expectedOrderStat_lt hi hin,
    hW.signal_strictMonoOn hn fun i hi hin => hM.expectedOrderStat_lt hi hin,
    fun x hx => hM.signal_eq_sub _ hn hx, fun y hy => hW.signal_eq_sub _ hn hy⟩

end MathlibExt.GameTheory.Matching.MatchingContest
