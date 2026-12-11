/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import MathlibExt.Probability.Distributions.BetaOrderStatistic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Independence.Basic

/-! # Rényi's representation for exponential order statistics

Sort `n` independent rate-one exponential observations. The first observation and the subsequent
spacings are independent exponentials of rates `n,n−1,…,1`. On each strict ordering chamber,
subtracting the prefix sums of lower bounds on the spacings reduces the joint tail to that of
the unshifted chamber. Exponential memorylessness supplies the factor for the translation.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Finset
open MathlibExt.Probability.Statistics.Measurement (orderStatistic)

namespace ProbabilityTheory

private instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private abbrev sampleLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => expMeasure 1

private def prefixSum {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j ∈ Finset.Iic i, w j

/-- The `i`-th spacing of a finite time vector: `xᵢ−xᵢ₋₁`, measuring the first from zero.
Index: `0 ≤ i < n`; the vector need not be increasing for the definition.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.1. -/
def consecutiveGap {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i - if h : i.val = 0 then 0 else x ⟨i.val - 1, by omega⟩

private lemma gap_prefix {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    consecutiveGap (prefixSum w) i = w i := by
  classical
  have hi : Finset.Iic i = insert i (Finset.Iio i) := by ext j; simp [le_iff_lt_or_eq, or_comm]
  rw [consecutiveGap, prefixSum, hi, sum_insert (by simp)]
  split_ifs with h
  · have he : Finset.Iio i = ∅ := by ext j; simp [Fin.lt_def, h]
    simp [he]
  · have he : Finset.Iic (⟨i.val - 1, by omega⟩ : Fin n) = Finset.Iio i := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_Iio, Fin.le_def, Fin.lt_def]
      omega
    simp [prefixSum, he]

private lemma gap_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) :
    consecutiveGap x i.succ = x i.succ - x i.castSucc := by
  simp [consecutiveGap, Fin.val_succ]
  rfl

private lemma gap_eq_iff {n : ℕ} {x y : Fin n → ℝ} :
    consecutiveGap x = consecutiveGap y ↔ x = y := by
  refine ⟨fun h => funext fun i => ?_, congrArg consecutiveGap⟩
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => simpa [consecutiveGap] using congrFun h 0
    | succ i ih =>
      have e := congrFun h i.succ
      simpa only [gap_succ, ih, sub_left_inj] using e

/-- Summing the consecutive spacings of a real vector through index `k` recovers `x k`.
Index: `0 ≤ k < n`; no ordering assumption on the vector is needed.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.1.2, Algorithm 1; telescoping. -/
theorem sum_consecutiveGap {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    ∑ j ∈ Finset.Iic k, consecutiveGap x j = x k :=
  congrFun (gap_eq_iff.mp (funext fun i => gap_prefix (consecutiveGap x) i)) k

private lemma gap_sub {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    consecutiveGap (fun j => x j - y j) i = consecutiveGap x i - consecutiveGap y i := by
  simp only [consecutiveGap]
  split_ifs <;> ring

private lemma gaps_pos {n : ℕ} (x : Fin n → ℝ) :
    (∀ i, 0 < consecutiveGap x i) ↔ (∀ i, 0 < x i) ∧ StrictMono x := by
  cases n with
  | zero => simp [StrictMono]
  | succ n =>
    have h0 : consecutiveGap x 0 = x 0 := by simp [consecutiveGap]
    have hs := gap_succ x
    constructor
    · intro h
      have hm := Fin.strictMono_iff_lt_succ.mpr (fun i => sub_pos.mp ((hs i) ▸ h i.succ))
      exact ⟨fun i => (h0 ▸ h 0).trans_le (hm.monotone (Fin.zero_le i)), hm⟩
    · rintro ⟨hp, hm⟩ i
      refine Fin.cases (h0 ▸ hp 0) (fun j => ?_) i
      rw [hs, sub_pos]
      exact Fin.strictMono_iff_lt_succ.mp hm j

private lemma sum_prefix {n : ℕ} (w : Fin n → ℝ) :
    ∑ i, prefixSum w i = ∑ j, ((n - j.val : ℕ) : ℝ) * w j := by
  classical
  have hI (i : Fin n) : Finset.Iic i = univ.filter (fun j => j ≤ i) := by ext; simp
  simp_rw [prefixSum, hI, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter fun i : Fin n => j ≤ i) = Finset.Ici j := by ext; simp
  simp [h, Fin.card_Ici, nsmul_eq_mul]

private lemma exp_tail {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (expMeasure r).real (Ioi t) = exp (-(r * max 0 t)) := by
  let := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq hr]
  by_cases h : 0 ≤ t
  · simp [h]
  · simp [h, max_eq_left (le_of_not_ge h)]

private lemma residual_shift {a : ℝ} (ha : 0 ≤ a) :
    ((expMeasure 1).restrict (Ioi a)).map (fun x => x - a) =
      ENNReal.ofReal (exp (-a)) • expMeasure 1 := by
  let c := ENNReal.ofReal (exp (-a))
  let μ := expMeasure 1
  have : IsFiniteMeasure (c • μ) := μ.smul_finite ENNReal.ofReal_ne_top
  change ((μ.restrict (Ioi a)).map _) = c • μ
  apply Measure.ext_of_Iic
  intro t
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic,
    measureReal_restrict_apply ((by fun_prop : Measurable (fun x : ℝ => x - a)) measurableSet_Iic),
    measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (exp_pos _).le]
  by_cases h : 0 ≤ t
  · have he : (fun x : ℝ => x - a) ⁻¹' Iic t ∩ Ioi a = Iic (a + t) \ Iic a := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, Set.mem_sdiff]
      constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    rw [he, measureReal_sdiff (Set.Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic]
    simp only [μ, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, ite_eq_left ha, ite_eq_left h,
      ite_eq_left (add_nonneg ha h), one_mul, neg_add, exp_add]
    ring
  · have he : (fun x : ℝ => x - a) ⁻¹' Iic t ∩ Ioi a = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi,
        Set.notMem_empty, iff_false]
      rintro ⟨_, _⟩
      linarith
    rw [he]
    simp [μ, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, h]

private lemma joint_residual_shift {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ((sampleLaw n).restrict (Set.univ.pi fun i => Ioi (b i))).map
      (fun x i => x i - b i) = (∏ i, ENNReal.ofReal (exp (-b i))) • sampleLaw n := by
  unfold sampleLaw
  rw [Measure.restrict_pi_pi, Measure.pi_map_pi (fun i => (by fun_prop :
    Measurable (fun x : ℝ => x - b i)).aemeasurable)]
  simp_rw [residual_shift (hb _)]
  have (i : Fin n) : IsFiniteMeasure (ENNReal.ofReal (exp (-b i)) • expMeasure 1) :=
    (expMeasure 1).smul_finite ENNReal.ofReal_ne_top
  apply Measure.pi_eq
  intro s _
  simp only [smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib]

private def chamber {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∀ i, a i < consecutiveGap (z ∘ σ) i}

private lemma measurable_chamber {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → ℝ) :
    MeasurableSet (chamber σ a) := by
  unfold chamber
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  unfold consecutiveGap
  split_ifs <;> exact measurableSet_lt measurable_const (by fun_prop)

private lemma chamber_sort {n : ℕ} {σ : Equiv.Perm (Fin n)} {a z : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hz : z ∈ chamber σ a) : σ = Tuple.sort z := by
  have hm := ((gaps_pos _).1 (fun i => (ha i).trans_lt (hz i))).2
  refine Tuple.eq_sort_iff.mpr ⟨hm.monotone, fun i j _ he => ?_⟩
  exact le_of_eq (congrArg σ (hm.injective he))

private lemma chamber_mass {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    sampleLaw n (chamber σ a) =
      ENNReal.ofReal (exp (-(∑ i, ((n - i.val : ℕ) : ℝ) * a i))) *
        sampleLaw n (chamber σ 0) := by
  let b := prefixSum a ∘ σ.symm
  have hb (i : Fin n) : 0 ≤ b i := Finset.sum_nonneg fun j _ => ha j
  have he (z : Fin n → ℝ) (i : Fin n) :
      consecutiveGap ((fun j => z j - b j) ∘ σ) i = consecutiveGap (z ∘ σ) i - a i := by
    change consecutiveGap (fun k => z (σ k) - prefixSum a (σ.symm (σ k))) i = _
    simp only [Equiv.symm_apply_apply, gap_sub, gap_prefix, Function.comp_def]
  have hset : (fun z i => z i - b i) ⁻¹' chamber σ 0 ∩ (Set.univ.pi fun i => Ioi (b i)) =
      chamber σ a := by
    ext z
    constructor
    · rintro ⟨hz, _⟩ i
      have h := hz i
      simpa only [he, Pi.zero_apply, sub_pos] using h
    · intro hz
      have hpos : ∀ i, 0 < consecutiveGap ((fun j => z j - b j) ∘ σ) i := fun i => by
        rw [he, sub_pos]
        exact hz i
      refine ⟨hpos, Set.mem_univ_pi.mpr (fun i => ?_)⟩
      simpa [Function.comp_def] using sub_pos.mp (((gaps_pos _).1 hpos).1 (σ.symm i))
  have H := congrArg (fun M : Measure (Fin n → ℝ) => M (chamber σ 0)) (joint_residual_shift b hb)
  rw [Measure.map_apply (by fun_prop) (measurable_chamber σ 0),
    Measure.restrict_apply ((by fun_prop : Measurable (fun (z : Fin n → ℝ) i => z i - b i))
      (measurable_chamber σ 0)), hset, smul_apply, smul_eq_mul] at H
  rw [H, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]
  congr 3
  exact congrArg Neg.neg ((Equiv.sum_comp σ.symm (prefixSum a)).trans (sum_prefix a))

/-- A finite sample of independent unit exponentials consists almost surely of positive,
pairwise distinct observations. This includes the empty sample.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.1.3; derived here from the
atomless exponential law and independence. -/
theorem ae_pos_injective_unitExponential (n : ℕ) :
    ∀ᵐ z ∂(Measure.pi (fun _ : Fin n => expMeasure 1)), (∀ i, 0 < z i) ∧ Function.Injective z := by
  have hp (i : Fin n) : ∀ᵐ z ∂sampleLaw n, 0 < z i := by
    apply ae_iff.mpr
    simp only [not_lt]
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    change (sampleLaw n).real (Function.eval i ⁻¹' Iic (0 : ℝ)) = 0
    rw [← map_measureReal_apply (measurable_pi_apply i) measurableSet_Iic,
      (measurePreserving_eval (fun _ : Fin n => expMeasure 1) i).map_eq, ← cdf_eq_real,
      cdf_expMeasure_eq zero_lt_one]
    simp
  have hI : iIndepFun (fun (i : Fin n) (z : Fin n → ℝ) => z i) (sampleLaw n) :=
    iIndepFun_pi (μ := fun _ => expMeasure 1) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hν (i : Fin n) : (sampleLaw n).map (Function.eval i) = expMeasure 1 :=
    (measurePreserving_eval (fun _ : Fin n => expMeasure 1) i).map_eq
  have hne (i j : Fin n) (hij : i ≠ j) : ∀ᵐ z ∂sampleLaw n, z i ≠ z j := by
    let := (by unfold expMeasure gammaMeasure; infer_instance : NullSingletonClass (expMeasure 1))
    let f (z : Fin n → ℝ) := (z i, z j)
    have hd : MeasurableSet {v : ℝ × ℝ | v.1 ≠ v.2} := (measurableSet_eq_fun
      measurable_fst measurable_snd).compl
    have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).mp (hI.indepFun hij)
    change (sampleLaw n).map f = ((sampleLaw n).map (Function.eval i)).prod
      ((sampleLaw n).map (Function.eval j)) at h
    rw [hν i, hν j] at h
    apply (ae_map_iff (by dsimp [f]; fun_prop : AEMeasurable f (sampleLaw n)) hd).mp
    rw [h, Measure.ae_prod_iff_ae_ae hd]
    exact ae_of_all _ fun x => ((expMeasure 1).ae_ne x).mono fun _ he => he.symm
  have hij (i j : Fin n) : ∀ᵐ z ∂sampleLaw n, z i = z j → i = j := by
    by_cases h : i = j
    · exact ae_of_all _ fun _ _ => h
    · exact (hne i j h).mono fun _ hne he => (hne he).elim
  filter_upwards [ae_all_iff.2 hp, ae_all_iff.2 (fun i => ae_all_iff.2 (hij i))] with z h0 h
  exact ⟨h0, fun {i j} => h i j⟩

private lemma chamber_union {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    {z | ∀ i, a i < consecutiveGap (orderStatistic z) i} = ⋃ σ, chamber σ a := by
  ext z
  constructor
  · exact fun h => Set.mem_iUnion.mpr ⟨Tuple.sort z, h⟩
  · intro h
    obtain ⟨σ, hs⟩ := Set.mem_iUnion.mp h
    rw [chamber_sort ha hs] at hs
    exact hs

private lemma chamber_disjoint {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Pairwise (Function.onFun Disjoint (fun σ : Equiv.Perm (Fin n) => chamber σ a)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hz hw =>
    h ((chamber_sort ha hz).trans (chamber_sort ha hw).symm)

private lemma good_gaps (n : ℕ) :
    ∀ᵐ z ∂sampleLaw n, ∀ i, 0 < consecutiveGap (orderStatistic z) i := by
  filter_upwards [ae_pos_injective_unitExponential n] with z hz
  exact (gaps_pos _).2 ⟨fun i => hz.1 _, (Tuple.monotone_sort z).strictMono_of_injective
    (hz.2.comp (Tuple.sort z).injective)⟩

private lemma spacing_orthant {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    sampleLaw n {z | ∀ i, a i < consecutiveGap (orderStatistic z) i} =
      ENNReal.ofReal (exp (-(∑ i, ((n - i.val : ℕ) : ℝ) * a i))) := by
  have h0 : sampleLaw n (⋃ σ : Equiv.Perm (Fin n), chamber σ 0) = 1 := by
    rw [← chamber_union 0 (fun _ => le_rfl)]
    have hm : MeasurableSet (⋃ σ : Equiv.Perm (Fin n), chamber σ 0) :=
      MeasurableSet.iUnion fun σ => measurable_chamber σ 0
    rw [← chamber_union 0 (fun _ => le_rfl)] at hm
    exact (prob_compl_eq_zero_iff hm).mp (ae_iff.mp (good_gaps n))
  rw [chamber_union a ha, measure_iUnion (chamber_disjoint a ha)
    (fun σ => measurable_chamber σ a), tsum_fintype]
  simp_rw [chamber_mass _ a ha]
  rw [measure_iUnion (chamber_disjoint 0 (fun _ => le_rfl)) (fun σ => measurable_chamber σ 0),
    tsum_fintype] at h0
  rw [← Finset.mul_sum, h0, mul_one]

private def spanning_tails (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.FiniteSpanningSetsIn (Set.range Ioi) where
  set k := Ioi (-(k : ℝ))
  set_mem k := ⟨_, rfl⟩
  finite _ := measure_lt_top _ _
  spanning := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)
    exact Set.mem_iUnion.mpr ⟨k, by change -(k : ℝ) < x; linarith⟩

/-- Rényi's representation: the spacings of the order statistics of a unit exponential sample,
with the first measured from zero, have the joint product law of rates `n,n−1,…,1`.
Sample: `n` independent unit exponentials; the empty product is included.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §§2.3, 3.1.2–3.1.3; the joint
order-statistic identification is derived here by translating each ordering chamber. -/
theorem exponential_order_spacings (n : ℕ) :
    HasLaw (fun z : Fin n → ℝ => consecutiveGap (orderStatistic z))
      (Measure.pi (fun i : Fin n => expMeasure ((n - i.val : ℕ) : ℝ)))
      (Measure.pi (fun _ : Fin n => expMeasure 1)) := by
  let rates (i : Fin n) : ℝ := (n - i.val : ℕ)
  have hr (i : Fin n) : 0 < rates i := Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt)
  have (i : Fin n) : IsProbabilityMeasure (expMeasure (rates i)) :=
    isProbabilityMeasure_expMeasure (hr i)
  have hm : Measurable (fun z : Fin n → ℝ => consecutiveGap (orderStatistic z)) := by
    apply Measurable.of_eval
    intro i
    unfold consecutiveGap
    split_ifs
    · simpa only [sub_zero] using measurable_orderStatistic i
    · exact (measurable_orderStatistic i).sub (measurable_orderStatistic _)
  refine ⟨hm.aemeasurable, Eq.symm ?_⟩
  apply Measure.pi_eq_generateFrom (μ := fun i => expMeasure (rates i))
    (C := fun _ => Set.range Ioi) (fun _ => (borel_eq_generateFrom_Ioi (α := ℝ)).symm)
    (fun _ => isPiSystem_Ioi) (fun i => spanning_tails _)
  intro s hs
  choose a ha using hs
  have hS : s = fun i => Ioi (a i) := funext fun i => (ha i).symm
  rw [hS]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)]
  have he : (fun z : Fin n → ℝ => consecutiveGap (orderStatistic z)) ⁻¹'
      (Set.univ.pi fun i => Ioi (a i))
      =ᵐ[sampleLaw n] {z | ∀ i, max 0 (a i) < consecutiveGap (orderStatistic z) i} := by
    filter_upwards [good_gaps n] with z hz
    simp [max_lt_iff, hz]
  rw [measure_congr he, spacing_orthant _ (fun _ => le_max_left _ _)]
  have hfactor (i : Fin n) : expMeasure (rates i) (Ioi (a i)) =
      ENNReal.ofReal (exp (-(rates i * max 0 (a i)))) := by
    rw [← exp_tail (hr i), ofReal_measureReal]
  simp_rw [hfactor]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]

end ProbabilityTheory

end
