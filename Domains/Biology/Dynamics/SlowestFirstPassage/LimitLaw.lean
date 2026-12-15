/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SlowestFirstPassage.PoissonCount
public import MathlibExt.Probability.Distributions.Gumbel
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Probability.Distributions.GammaConvolution

/-!
# Logarithmic arrival times of a unit-rate Poisson process

The variables `-log (E₁ + ⋯ + E_{k+1})` for independent unit-rate exponentials, their
distribution functions (an upper incomplete gamma integral, and the standard Gumbel law for
`k = 0`), their joint distribution function, and the absence of atoms.
-/

@[expose] public section

namespace WantedExt.Biology.SlowestFirstPassageWanted

open MeasureTheory ProbabilityTheory Real

/-- The limit variable `-log (E₁ + ⋯ + E_{k+1})`, with `E₁` indexed by zero. -/
noncomputable def logArrival {Ω : Type*} (E : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  -log (∑ i ∈ Finset.range (k + 1), E i ω)

theorem measurable_logArrival {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Ω → ℝ}
    (hE : ∀ i, Measurable (E i)) (k : ℕ) : Measurable (logArrival E k) :=
  (Finset.measurable_sum _ fun i _ => hE i).log.neg

open PoissonProcess

private lemma hasLaw_exp_one {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {E : ℕ → Ω → ℝ}
    (hElaw : ∀ i, HasLaw (E i) (expMeasure 1) Q) :
    ∀ i, HasLaw (E i) (expMeasure ((1 : NNReal) : ℝ)) Q := by
  simpa using hElaw

private lemma hasLaw_arrivalTime_one {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {E : ℕ → Ω → ℝ} (hEindep : iIndepFun E Q) (hElaw : ∀ i, HasLaw (E i) (expMeasure 1) Q)
    (n : ℕ) : HasLaw (arrivalTime E (n + 1)) (gammaMeasure (n + 1) 1) Q := by
  simpa using hasLaw_arrivalTime one_pos (hasLaw_exp_one hElaw) hEindep n

private lemma ae_arrivalTime_pos {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {E : ℕ → Ω → ℝ} (hElaw : ∀ i, HasLaw (E i) (expMeasure 1) Q) :
    ∀ᵐ ω ∂Q, ∀ n, 0 < arrivalTime E (n + 1) ω := by
  filter_upwards [ae_interarrival_pos one_pos (hasLaw_exp_one hElaw)] with ω hω n
  exact Finset.sum_pos (fun i _ => hω i) Finset.nonempty_range_add_one

private lemma ae_arrivalTime_ne {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {E : ℕ → Ω → ℝ} (hEindep : iIndepFun E Q) (hElaw : ∀ i, HasLaw (E i) (expMeasure 1) Q)
    (n : ℕ) (x : ℝ) : ∀ᵐ ω ∂Q, arrivalTime E (n + 1) ω ≠ x := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [(hasLaw_arrivalTime_one hEindep hElaw n).measure_eq (p := fun y => y = x)
    (measurableSet_singleton x), Set.ofPred_eq_eq_singleton, gammaMeasure,
    withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ Real.volume_singleton

private lemma neg_log_le_iff {x y : ℝ} (hx : 0 < x) : -log x ≤ y ↔ exp (-y) ≤ x := by
  rw [neg_le, le_log_iff_exp_le hx]

private lemma runningMax_mono {k : ℕ} (e : Fin (k + 1) → ℝ) : Monotone (runningMax e) := by
  intro m m' h
  exact Finset.sup'_mono e (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans h) _

private lemma le_runningMax {k : ℕ} (e : Fin (k + 1) → ℝ) (m : Fin (k + 1)) :
    e m ≤ runningMax e m :=
  Finset.le_sup' e (by simp)

private lemma exists_runningMax_eq {k : ℕ} (e : Fin (k + 1) → ℝ) (m : Fin (k + 1)) :
    ∃ m' ≤ m, runningMax e m = e m' := by
  obtain ⟨m', hm', h⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ.filter (· ≤ m))
    ⟨0, by simp⟩ e
  exact ⟨m', by simpa using hm', h⟩

private noncomputable def timeGrid {k : ℕ} (e : Fin (k + 1) → ℝ) (j : Fin (k + 2)) : NNReal :=
  if h : (j : ℕ) = 0 then 0 else (runningMax e ⟨j - 1, by omega⟩).toNNReal

private lemma timeGrid_zero {k : ℕ} (e : Fin (k + 1) → ℝ) : timeGrid e 0 = 0 := by
  simp [timeGrid]

private lemma timeGrid_succ {k : ℕ} (e : Fin (k + 1) → ℝ) (m : Fin (k + 1)) :
    timeGrid e m.succ = (runningMax e m).toNNReal := by
  simp [timeGrid]

private lemma timeGrid_mono {k : ℕ} (e : Fin (k + 1) → ℝ) : Monotone (timeGrid e) := by
  intro a b hab
  have hab' := Fin.le_def.1 hab
  unfold timeGrid
  split_ifs with ha hb hb
  · exact le_rfl
  · exact zero_le
  · omega
  · exact Real.toNNReal_le_toNNReal (runningMax_mono e (Fin.le_def.2 (by simp only; omega)))

private lemma coe_timeGrid_sub {k : ℕ} (e : Fin (k + 1) → ℝ) (he : ∀ m, 0 < e m)
    (i : Fin (k + 1)) :
    (((1 : NNReal) * (timeGrid e i.succ - timeGrid e i.castSucc) : NNReal) : ℝ) =
      poissonIncrement e i := by
  have hc : ∀ m, 0 ≤ runningMax e m := fun m => (he m).le.trans (le_runningMax e m)
  rw [one_mul, NNReal.coe_sub (timeGrid_mono e (Fin.castSucc_le_succ i)), timeGrid_succ,
    Real.coe_toNNReal _ (hc i)]
  by_cases h : (i : ℕ) = 0 <;> simp [timeGrid, poissonIncrement, h, Real.coe_toNNReal _ (hc _)]

private lemma succ_le_count_iff {Ω : Type*} {E : ℕ → Ω → ℝ} {ω : Ω} (hpos : ∀ i, 0 < E i ω)
    (hmono : Monotone fun t => count E t ω) (m : ℕ) (s : NNReal) :
    m + 1 ≤ count E s ω ↔ arrivalTime E (m + 1) ω ≤ s := by
  have h := isLeast_count_arrivalTime hpos (m + 1)
  constructor
  · intro hs
    exact NNReal.coe_le_coe.2 (h.2 hs)
  · intro hs
    refine h.1.trans (hmono ?_)
    exact NNReal.coe_le_coe.1 hs

private lemma sum_filter_le_tsub {k : ℕ} (F : Fin (k + 2) → ℕ) (hF : Monotone F)
    (m : Fin (k + 1)) :
    ∑ m' ∈ Finset.univ.filter (· ≤ m), (F m'.succ - F m'.castSucc) = F m.succ - F 0 := by
  induction m using Fin.induction with
  | zero =>
    have h : Finset.univ.filter (· ≤ (0 : Fin (k + 1))) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact Fin.le_zero_iff
    rw [h, Finset.sum_singleton, Fin.castSucc_zero]
  | succ i ih =>
    have hset : Finset.univ.filter (· ≤ i.succ) =
        insert i.succ (Finset.univ.filter (· ≤ i.castSucc)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
        Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      omega
    have hnot : i.succ ∉ Finset.univ.filter (· ≤ i.castSucc) := by
      simp [Fin.le_def]
    rw [hset, Finset.sum_insert hnot, ih]
    have h1 := hF (Fin.zero_le i.castSucc.succ)
    have h2 := hF (by simp [Fin.le_def] : i.castSucc.succ ≤ i.succ.succ)
    have h3 : i.succ.castSucc = i.castSucc.succ := rfl
    rw [h3]
    omega

private lemma measure_pi_eq_poissonCountProb (k : ℕ) (e : Fin (k + 1) → ℝ)
    (μ : Fin (k + 1) → NNReal) (hμ : ∀ i, (μ i : ℝ) = poissonIncrement e i) :
    (Measure.pi (fun i => poissonMeasure (μ i))
      {n : Fin (k + 1) → ℕ | ∀ m, ∑ m' ∈ Finset.univ.filter (· ≤ m), n m' ≤ m}).toReal =
      poissonCountProb k e := by
  unfold poissonCountProb
  have hset : {n : Fin (k + 1) → ℕ | ∀ m, ∑ m' ∈ Finset.univ.filter (· ≤ m), n m' ≤ m} =
      ↑((Finset.univ.filter (fun n : Fin (k + 1) → Fin (k + 1) => ∀ m : Fin (k + 1),
        ∑ m' ∈ Finset.univ.filter (· ≤ m), (n m' : ℕ) ≤ m)).image
          fun n i => (n i : ℕ)) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hb : ∀ i, n i < k + 1 := fun i => by
        have h1 := h i
        have h2 : n i ≤ ∑ m' ∈ Finset.univ.filter (· ≤ i), n m' :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)
        omega
      exact ⟨fun i => ⟨n i, hb i⟩, h, rfl⟩
    · rintro ⟨n', hn', rfl⟩
      exact hn'
  rw [hset, ← sum_measure_singleton, Finset.sum_image (fun a _ b _ h =>
    funext fun i => Fin.ext (congrFun h i)), ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity), hμ]

theorem logArrival_cdf {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (E : ℕ → Ω → ℝ) (hEindep : iIndepFun E Q)
    (hElaw : ∀ i, HasLaw (E i) (expMeasure 1) Q) (k : ℕ) (y : ℝ) :
    (Q {ω | logArrival E k ω ≤ y}).toReal =
      (∫ u in Set.Ici (exp (-y)), u ^ k * exp (-u)) / (k.factorial : ℝ) := by
  have hset : Q {ω | logArrival E k ω ≤ y} =
      Q {ω | arrivalTime E (k + 1) ω ∈ Set.Ici (exp (-y))} := by
    apply measure_congr
    filter_upwards [ae_arrivalTime_pos hElaw] with ω hω
    exact neg_log_le_iff (hω k)
  have hint : ∀ x ∈ Set.Ici (exp (-y)), gammaPDF (k + 1) 1 x =
      ENNReal.ofReal (x ^ k * exp (-x) / (k.factorial : ℝ)) := by
    intro x hx
    rw [gammaPDF_natCast_add_one_of_nonneg k 1 ((exp_pos _).le.trans hx)]
    congr 1
    rw [one_mul, one_pow]
    ring
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ici (exp (-y)))]
      fun x => x ^ k * exp (-x) / (k.factorial : ℝ) := by
    refine (ae_restrict_iff' measurableSet_Ici).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 ≤ x := (exp_pos _).le.trans hx
    positivity
  rw [hset, (hasLaw_arrivalTime_one hEindep hElaw k).measure_eq
    (p := fun x => x ∈ Set.Ici (exp (-y))) measurableSet_Ici, Set.ofPred_mem_eq, gammaMeasure,
    withDensity_apply _ measurableSet_Ici, setLIntegral_congr_fun measurableSet_Ici hint,
    ← integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop), integral_div]

theorem logArrival_zero_cdf {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (E : ℕ → Ω → ℝ)
    (hEindep : iIndepFun E Q) (hElaw : ∀ i, HasLaw (E i) (expMeasure 1) Q) (y : ℝ) :
    (Q {ω | logArrival E 0 ω ≤ y}).toReal = gumbelCDF 0 1 y := by
  rw [logArrival_cdf Q E hEindep hElaw 0 y, integral_Ici_eq_integral_Ioi]
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [integral_exp_neg_Ioi, gumbelCDF, sub_zero, div_one]

theorem logArrival_joint_cdf {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (E : ℕ → Ω → ℝ)
    (hEindep : iIndepFun E Q) (hElaw : ∀ i, HasLaw (E i) (expMeasure 1) Q) (k : ℕ)
    (z : Fin (k + 1) → ℝ) :
    (Q {ω | ∀ m : Fin (k + 1), logArrival E m ω ≤ z m}).toReal =
      poissonCountProb k (fun m => exp (-z m)) := by
  set e : Fin (k + 1) → ℝ := fun m => exp (-z m)
  have hc_pos : ∀ m, 0 < runningMax e m := fun m => (exp_pos _).trans_le (le_runningMax e m)
  have ht_succ : ∀ m : Fin (k + 1), (timeGrid e m.succ : ℝ) = runningMax e m := fun m => by
    rw [timeGrid_succ, Real.coe_toNNReal _ (hc_pos m).le]
  have hlaw := hasLaw_count_increments one_pos (hasLaw_exp_one hElaw) hEindep (k + 1)
    (timeGrid e) (timeGrid_mono e)
  have hB : MeasurableSet
      {n : Fin (k + 1) → ℕ | ∀ m, ∑ m' ∈ Finset.univ.filter (· ≤ m), n m' ≤ m} :=
    (Set.to_countable _).measurableSet
  have hne : ∀ᵐ ω ∂Q, ∀ m : Fin (k + 1), arrivalTime E (m + 1) ω ≠ runningMax e m :=
    ae_all_iff.2 fun m => ae_arrivalTime_ne hEindep hElaw m _
  have hkey : Q {ω | ∀ m : Fin (k + 1), logArrival E m ω ≤ z m} =
      Q {ω | ∀ m : Fin (k + 1), ∑ m' ∈ Finset.univ.filter (· ≤ m),
        (count E (timeGrid e m'.succ) ω - count E (timeGrid e m'.castSucc) ω) ≤ m} := by
    apply measure_congr
    filter_upwards [ae_interarrival_pos one_pos (hasLaw_exp_one hElaw),
      ae_count_monotone one_pos (hasLaw_exp_one hElaw) hEindep,
      ae_count_zero one_pos (hasLaw_exp_one hElaw), ae_arrivalTime_pos hElaw, hne]
      with ω hpos hmono h0 hSpos hneω
    have hSmono := (arrivalTime_strictMono hpos).monotone
    have h1 : (∀ m : Fin (k + 1), logArrival E m ω ≤ z m) ↔
        ∀ m : Fin (k + 1), e m ≤ arrivalTime E (m + 1) ω :=
      forall_congr' fun m => neg_log_le_iff (hSpos m)
    have h2 : (∀ m : Fin (k + 1), e m ≤ arrivalTime E (m + 1) ω) ↔
        ∀ m : Fin (k + 1), runningMax e m ≤ arrivalTime E (m + 1) ω := by
      constructor
      · intro h m
        obtain ⟨m', hm', hm'eq⟩ := exists_runningMax_eq e m
        rw [hm'eq]
        exact (h m').trans (hSmono (by have := Fin.le_def.1 hm'; omega))
      · intro h m
        exact (le_runningMax e m).trans (h m)
    have h3 : (∀ m : Fin (k + 1), runningMax e m ≤ arrivalTime E (m + 1) ω) ↔
        ∀ m : Fin (k + 1), runningMax e m < arrivalTime E (m + 1) ω :=
      ⟨fun h m => lt_of_le_of_ne (h m) (hneω m).symm, fun h m => (h m).le⟩
    have h4 : ∀ m : Fin (k + 1), runningMax e m < arrivalTime E (m + 1) ω ↔
        count E (timeGrid e m.succ) ω ≤ m := by
      intro m
      rw [← ht_succ, ← not_le, ← succ_le_count_iff hpos hmono, not_le, Nat.lt_succ_iff]
    have h5 : ∀ m : Fin (k + 1), ∑ m' ∈ Finset.univ.filter (· ≤ m),
        (count E (timeGrid e m'.succ) ω - count E (timeGrid e m'.castSucc) ω) =
          count E (timeGrid e m.succ) ω := by
      intro m
      rw [sum_filter_le_tsub (fun j => count E (timeGrid e j) ω) (hmono.comp (timeGrid_mono e)) m]
      simp [timeGrid_zero, h0]
    simp only [h5]
    rw [h1, h2, h3]
    exact forall_congr' h4
  rw [hkey, hlaw.measure_eq hB]
  exact measure_pi_eq_poissonCountProb k e _ (coe_timeGrid_sub e fun m => exp_pos _)

theorem logArrival_atom {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (E : ℕ → Ω → ℝ)
    (hEindep : iIndepFun E Q) (hElaw : ∀ i, HasLaw (E i) (expMeasure 1) Q) (k : ℕ) (c : ℝ) :
    Q {ω | logArrival E k ω = c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_arrivalTime_pos hElaw, ae_arrivalTime_ne hEindep hElaw k (exp (-c))]
    with ω hpos hne hmem
  apply hne
  have h : -log (arrivalTime E (k + 1) ω) = c := hmem
  rw [← h, neg_neg, exp_log (hpos k)]

end WantedExt.Biology.SlowestFirstPassageWanted
