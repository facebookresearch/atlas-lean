/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.YuleMarkedFamilies
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # Identification of the joint law of finite families of immigration counts -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace Domains.Biology.PopulationGenetics.YuleImmigration

private lemma poisson_exp_lintegral (r : ℝ≥0) (c : ℝ) :
    (∫⁻ k, ENNReal.ofReal (exp (c * (k:ℝ))) ∂poissonMeasure r) =
      ENNReal.ofReal (exp (r * (exp c-1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ) * exp c)).mul_left (exp (-r))
  have hs : HasSum (fun k : ℕ ↦ exp (c*(k:ℝ)) * (exp (-r) * r^k / k.factorial))
      (exp (r * (exp c-1))) := by
    convert h using 1
    · funext k; rw [mul_comm c, exp_nat_mul, mul_pow]; ring
    · rw [← exp_eq_exp_ℝ, ← exp_add]; congr 1; ring
  rw [lintegral_countable', ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
    hs.summable]
  apply tsum_congr
  intro k
  rw [poissonMeasure_singleton, ENNReal.ofReal_mul (exp_pos _).le]

private lemma pi_poisson_exp {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (c : ι → ℝ) :
    (∫⁻ x : ι → ℕ, ENNReal.ofReal (exp (∑ i, c i * (x i : ℝ))) ∂Measure.pi
      (fun i ↦ poissonMeasure (r i))) = ENNReal.ofReal (exp (∑ i, r i * (exp (c i)-1))) := by
  let f (i : ι) (n : ℕ) := ENNReal.ofReal (exp (c i * (n:ℝ)))
  have hf (i : ι) : Measurable (f i) := measurable_from_nat
  have hi : iIndepFun (fun i (x : ι → ℕ) ↦ f i (x i)) (Measure.pi fun i ↦ poissonMeasure (r i)) :=
    iIndepFun_pi (fun i ↦ (hf i).aemeasurable)
  simp only [exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (exp_pos _).le)]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
    (fun i ↦ (hf i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  exact ((measurePreserving_eval (fun j ↦ poissonMeasure (r j)) i).lintegral_comp (hf i)).trans
    (poisson_exp_lintegral (r i) (c i))

/-- A finite vector of natural-valued Yule-family counts has the product of the Poisson laws
with rates `r i` if every real exponential moment is the exponential of
`∑ i, r i * (exp (c i) - 1)`. The coordinates are required to be almost everywhere measurable.

Sources: derived here by characteristic-function uniqueness to identify the marked-count laws of
da Silva, Jamshidpey and Tavaré, arXiv:2210.07307v2, §3, Theorem 1. -/
private theorem hasLaw_pi_poisson_of_exp {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℕ} (hm : ∀ i, AEMeasurable (X i) P)
    (r : ι → ℝ≥0) (h : ∀ c : ι → ℝ,
      (∫⁻ ω, ENNReal.ofReal (exp (∑ i, c i * (X i ω : ℝ))) ∂P) =
        ENNReal.ofReal (exp (∑ i, r i * (exp (c i)-1)))) :
    HasLaw (fun ω i ↦ X i ω) (Measure.pi fun i ↦ poissonMeasure (r i)) P := by
  classical
  let Q := Measure.pi fun i ↦ poissonMeasure (r i)
  let emb (x : ι → ℕ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (x i : ℝ))
  let X' (ω : Ω) := emb (fun i ↦ X i ω)
  have hemb : Measurable emb := measurable_of_countable _
  have hm' : AEMeasurable X' P := hemb.comp_aemeasurable (aemeasurable_pi_iff.mpr hm)
  have hcast (x : ι → ℕ) (t : EuclideanSpace ℝ ι) (u : ℝ) :
      u * inner ℝ (emb x) t = ∑ i, (u*t i)*(x i : ℝ) := by
    simp only [emb, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change u * (t i * (x i : ℝ)) = _
    ring
  have hpush : P.map X' = Q.map emb := by
    apply Measure.ext_of_charFun
    ext1 t
    rw [charFun_map_eq_charFun_map_inner_one hm', charFun_map_eq_charFun_map_inner_one
      hemb.aemeasurable, ← complexMGF_mul_I (by fun_prop), ← complexMGF_mul_I (by fun_prop)]
    let A (ω : Ω) := inner ℝ (X' ω) t
    let B (x : ι → ℕ) := inner ℝ (emb x) t
    have hL (u : ℝ) : (∫⁻ ω, ENNReal.ofReal (exp (u * A ω)) ∂P) =
        ENNReal.ofReal (exp (∑ i, r i * (exp (u*t i)-1))) := by
      simpa only [A, X', hcast] using h (fun i ↦ u*t i)
    have hR (u : ℝ) : (∫⁻ x, ENNReal.ofReal (exp (u * B x)) ∂Q) =
        ENNReal.ofReal (exp (∑ i, r i * (exp (u*t i)-1))) := by
      simpa only [B, hcast, Q] using pi_poisson_exp r (fun i ↦ u*t i)
    have hmgf : mgf A P = mgf B Q := by
      funext u
      rw [mgf, mgf, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
        (fun _ ↦ (exp_pos _).le)) (by dsimp [A]; fun_prop),
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
        (fun _ ↦ (exp_pos _).le)) (measurable_of_countable _).aestronglyMeasurable, hL, hR]
    have hset : integrableExpSet A P = univ := by
      apply Set.eq_univ_of_forall
      intro u
      refine ⟨(by dsimp [A]; fun_prop), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ ↦ (exp_pos _).le)), hL]
      exact ENNReal.ofReal_lt_top
    apply eqOn_complexMGF_of_mgf hmgf
    simp [hset]
  let recov (x : EuclideanSpace ℝ ι) (i : ι) := ⌊x i⌋₊
  have hrec : Measurable recov := by dsimp [recov]; fun_prop
  have hf (x : ι → ℕ) : recov (emb x) = x := by ext i; simp [recov, emb]
  refine ⟨aemeasurable_pi_iff.mpr hm, ?_⟩
  have hh := congrArg (Measure.map recov) hpush
  rw [AEMeasurable.map_map_of_aemeasurable hrec.aemeasurable hm',
    Measure.map_map hrec hemb] at hh
  simpa only [Function.comp_def, X', hf, Measure.map_id'] using hh

/-- Let `N = PoissonProcess.count T t ω`. Sum the indicator of `A` at the pair consisting of
immigrant `k`'s arrival time and holding-time sequence over the prefix `0 ≤ k < N`. When the
arrival times are ordered and only finitely many are at most `t`, this prefix consists exactly
of the immigrants arriving by `t`, so the sum counts those whose pair lies in `A`. This holds
almost surely under the Yule immigration model with positive immigration rate.

Sources: da Silva, Jamshidpey and Tavaré, arXiv:2210.07307v2, §3 (marking families according
to their observed birth histories). -/
@[expose] public noncomputable def familyMarkCount {Ω : Type*} (T : ℕ → Ω → ℝ)
    (E : ℕ → ℕ → Ω → ℝ) (t : ℝ≥0) (A : Set (ℝ × (ℕ → ℝ))) (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.range (PoissonProcess.count T t ω), A.indicator 1
    (PoissonProcess.arrivalTime T (k+1) ω, fun j ↦ E k j ω)

private lemma aemeasurable_familyMarkCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ} (h : IsYuleImmigration θ T E P)
    (hθ : 0 < θ) (t : ℝ≥0) {A : Set (ℝ × (ℕ → ℝ))} (hA : MeasurableSet A) :
    AEMeasurable (familyMarkCount T E t A) P := by
  let p (ω : Ω) (k : ℕ) := (PoissonProcess.arrivalTime T (k+1) ω, fun j ↦ E k j ω)
  have hm : AEMeasurable p P := aemeasurable_pi_iff.mpr fun k ↦
    ((PoissonProcess.hasLaw_arrivalTime hθ h.hasLaw_interarrival h.iIndepFun_interarrival k)
      |>.aemeasurable.prodMk
      (aemeasurable_pi_iff.mpr fun j ↦ (h.hasLaw_holding k j).aemeasurable))
  have hn := (PoissonProcess.hasLaw_count hθ h.hasLaw_interarrival
    h.iIndepFun_interarrival t).aemeasurable
  let f (z : ℕ × (ℕ → ℝ × (ℕ → ℝ))) := ∑ k ∈ Finset.range z.1,
    A.indicator (1 : (ℝ × (ℕ → ℝ)) → ℕ) (z.2 k)
  have hf : Measurable f := measurable_from_prod_countable_right fun n ↦
    Finset.measurable_sum (Finset.range n) fun k _ ↦
      (measurable_one.indicator hA).comp (measurable_pi_apply k)
  exact hf.comp_aemeasurable (hn.prodMk hm)

/-- Poisson marking of the Yule immigrants: for a finite family of pairwise disjoint measurable
sets `A i` of time-history pairs, their joint counts through `t` have the product of Poisson
laws, with parameters `θ ∫₀ᵗ q_i(x) dx`, where `q_i(x)` is the probability that `(x,w) ∈ A i`
for a fresh Yule family history `w`.

Sources: da Silva, Jamshidpey and Tavaré, arXiv:2210.07307v2, §3, independent marking in the
proofs of Lemmas 1–2 and Theorem 1. -/
public theorem IsYuleImmigration.hasLaw_familyMarkCount {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ}
    (h : IsYuleImmigration θ T E P) (hθ : 0 < θ) (t : ℝ≥0) (A : ι → Set (ℝ × (ℕ → ℝ)))
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (fun i j ↦ Disjoint (A i) (A j))) :
    HasLaw (fun ω i ↦ familyMarkCount T E t (A i) ω) (Measure.pi fun i ↦ poissonMeasure
      ((θ:ℝ) * ∫ x in (0:ℝ)..t, familyHoldingLaw.real (Prod.mk x ⁻¹' A i)).toNNReal) P := by
  classical
  have := h.isProbabilityMeasure hθ
  let q (i : ι) (x : ℝ) := familyHoldingLaw.real (Prod.mk x ⁻¹' A i)
  have hqm (i : ι) : Measurable (q i) :=
    ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (hm i))
  have hq0 (i : ι) (x : ℝ) : 0 ≤ q i x := measureReal_nonneg
  have hq1 (i : ι) (x : ℝ) : q i x ≤ 1 := measureReal_le_one
  have hqi (i : ι) (a b : ℝ) : IntervalIntegrable (q i) volume a b :=
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (hqm i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_of_nonneg (hq0 i x)] using hq1 i x)
  have hrate (i : ι) : 0 ≤ (θ:ℝ) * ∫ x in (0:ℝ)..t, q i x := mul_nonneg θ.coe_nonneg
    (intervalIntegral.integral_nonneg t.coe_nonneg (fun x _ ↦ hq0 i x))
  apply hasLaw_pi_poisson_of_exp (fun i ↦ aemeasurable_familyMarkCount h hθ t (hm i))
  intro c
  let w (z : ℝ × (ℕ → ℝ)) := exp (∑ i, (A i).indicator (fun _ ↦ c i) z)
  have hw : Measurable w := Real.continuous_exp.measurable.comp
    (Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hm i))
  let g (x : ℝ) := 1 + ∑ i, (exp (c i)-1) * q i x
  have hgm : Measurable g := measurable_const.add (Finset.measurable_sum _ fun i _ ↦
    (hqm i).const_mul _)
  have hsi (a b : ℝ) : IntervalIntegrable (fun x ↦ ∑ i, (exp (c i)-1) * q i x) volume a b := by
    convert IntervalIntegrable.sum Finset.univ
      (fun i _ ↦ (hqi i a b).const_mul (exp (c i)-1)) using 1
    funext x
    rw [Finset.sum_apply]
  have hgi (a b : ℝ) : IntervalIntegrable g volume a b := intervalIntegrable_const.add (hsi a b)
  have he (z) : w z = 1 + ∑ i, (A i).indicator (fun _ ↦ exp (c i)-1) z := by
    by_cases hz : ∃ j, z ∈ A j
    · obtain ⟨j,hj⟩ := hz
      have ho (i) (hij : i ≠ j) : z ∉ A i := fun hi ↦ Set.disjoint_left.mp (hd hij) hi hj
      simp only [w]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ indicator_of_notMem (ho i hij) _) (by simp),
        Finset.sum_eq_single j (fun i _ hij ↦ indicator_of_notMem (ho i hij) _) (by simp),
        indicator_of_mem hj, indicator_of_mem hj]
      ring
    · simp only [not_exists] at hz
      simp [w, hz]
  have hsec (x : ℝ) (i : ι) : MeasurableSet (Prod.mk x ⁻¹' A i) :=
    (hm i).preimage (measurable_const.prodMk measurable_id)
  have hwint (x : ℝ) : Integrable (fun y ↦ w (x,y)) familyHoldingLaw := by
    simp_rw [he]
    apply (integrable_const _).add
    apply integrable_finsetSum
    intro i _
    exact (integrable_const _).indicator (hsec x i)
  have hmean (x : ℝ) : (∫ y, w (x,y) ∂familyHoldingLaw) = g x := by
    have hpre (i : ι) (y : ℕ → ℝ) : (A i).indicator (fun _ ↦ exp (c i)-1) (x,y) =
        (Prod.mk x ⁻¹' A i).indicator (fun _ ↦ exp (c i)-1) y := by
      by_cases hh : (x,y) ∈ A i <;> simp [Set.indicator, hh]
    simp_rw [he, hpre]
    rw [integral_add (integrable_const (1:ℝ)) (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_const (exp (c i)-1)).indicator (hsec x i)), integral_finsetSum _ fun i _ ↦
      (integrable_const (exp (c i)-1)).indicator (hsec x i)]
    simp only [g, integral_const, probReal_univ, one_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simpa [smul_eq_mul, mul_comm, q] using integral_indicator_const (exp (c i)-1) (hsec x i)
  have hgv (x : ℝ) : 0 ≤ g x := by rw [← hmean]; apply integral_nonneg; intro; exact (exp_pos _).le
  have hww (x : ℝ) : ∫⁻ y, ENNReal.ofReal (w (x,y)) ∂familyHoldingLaw = ENNReal.ofReal (g x) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hwint x) (Filter.Eventually.of_forall
      fun _ ↦ (exp_pos _).le), hmean]
  have hmark := h.lintegral_prod_marked_arrivals hθ (v := fun x y ↦ ENNReal.ofReal (w (x,y)))
    (ENNReal.measurable_ofReal.comp hw) hgm hgv hgi hww t
  have hsum (ω : Ω) : ∑ i, c i * (familyMarkCount T E t (A i) ω : ℝ) =
      ∑ k ∈ Finset.range (PoissonProcess.count T t ω), ∑ i, (A i).indicator (fun _ ↦ c i)
        (PoissonProcess.arrivalTime T (k+1) ω, fun j ↦ E k j ω) := by
    simp only [familyMarkCount, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : (PoissonProcess.arrivalTime T (k+1) ω, fun j ↦ E k j ω) ∈ A i <;> simp [hh]
  have hprod (ω : Ω) : ENNReal.ofReal (exp (∑ i, c i * (familyMarkCount T E t (A i) ω : ℝ))) =
      ∏ k ∈ Finset.range (PoissonProcess.count T t ω), ENNReal.ofReal
        (w (PoissonProcess.arrivalTime T (k+1) ω, fun j ↦ E k j ω)) := by
    rw [hsum, exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (exp_pos _).le)]
  simp_rw [hprod]
  rw [hmark]
  congr 2
  change (θ:ℝ) * ((∫ x in (0:ℝ)..t, 1 + ∑ i, (exp (c i)-1) * q i x) - t) =
    ∑ i, (((θ:ℝ) * ∫ x in (0:ℝ)..t, q i x).toNNReal : ℝ) * (exp (c i)-1)
  simp_rw [Real.coe_toNNReal _ (hrate _)]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hsi 0 t),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
    intervalIntegral.integral_finsetSum (fun i _ ↦ (hqi i _ _).const_mul _), add_sub_cancel_left,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul]
  ring

end Domains.Biology.PopulationGenetics.YuleImmigration
