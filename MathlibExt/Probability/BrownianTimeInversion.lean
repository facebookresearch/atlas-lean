/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
import MathlibExt.Probability.BlumenthalZeroOne
import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.BrownianQuadraticVariation
import Mathlib.Tactic

/-!
# Brownian time inversion and the tail zero–one law

The finite-dimensional inversion theorem already gives a pre-Brownian motion. Its continuous
modification agrees with the explicit transformed path on a countable dense subset of positive
times, and hence everywhere there. Agreement also holds at zero. This yields path continuity
at the singular endpoint without any prior growth bound at infinity.

Time inversion turns tail observations into observations near time zero, where Blumenthal’s
law applies. At time one, different starting points give equivalent Gaussian laws and the
same independent future increments, so the zero–one alternative is the same for all starts.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma measurable_version {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) :
    ∃ W : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (W t)) ∧ (∀ ω, Continuous (W · ω)) ∧
      (∀ t, X t =ᵐ[P] W t) ∧ IsBrownianReal W P := by
  have : IsProbabilityMeasure P := (hX.hasLaw_eval 1).isProbabilityMeasure
  let V (t : ℝ≥0) := (hX.aemeasurable t).mk (X t)
  have he (t) : X t =ᵐ[P] V t := (hX.aemeasurable t).ae_eq_mk
  obtain ⟨W, hm, hc, hWV, hW⟩ := (hX.congr he).exists_isBrownianReal_modification
    (fun t ↦ (hX.aemeasurable t).measurable_mk)
  have hagree (t) : X t =ᵐ[P] W t := (he t).trans (hWV t).symm
  exact ⟨W, hm, hc, hagree, hW⟩

/-- **Brownian time inversion.** If $B$ is a standard real Brownian motion from zero, the
process $X_0=0$, $X_t=tB_{1/t}$ for $t>0$, is itself a Brownian motion, with almost surely
continuous paths on the entire nonnegative time axis.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§7.2, Theorem 7.2.6, p. 363](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=371). -/
public theorem IsBrownianReal.timeInversion (hB : IsBrownianReal B P) :
    IsBrownianReal (fun (t : ℝ≥0) ω ↦ (t : ℝ) * B (1 / t) ω) P := by
  let X (t : ℝ≥0) (ω : Ω) := (t : ℝ) * B (1 / t) ω
  have hX : IsPreBrownianReal X P := hB.toIsPreBrownianReal.inv
  obtain ⟨W, _, hc, hagree, _⟩ := measurable_version hX
  let D := Set.Ioi (0 : ℝ≥0)
  have : Nonempty D := ⟨⟨1, zero_lt_one⟩⟩
  let d := TopologicalSpace.denseSeq D
  refine ⟨hX, ?_⟩
  filter_upwards [ae_all_iff.2 (fun n : ℕ ↦ hagree (d n)), hB.cont, hagree 0] with ω hd hpath hzero
  have hinv : Continuous (fun t : D ↦ (1 : ℝ≥0) / t.val) :=
    continuous_const.div₀ continuous_subtype_val
      fun t ↦ (show (0 : ℝ≥0) < t.val from t.property).ne'
  have hXc : Continuous (fun t : D ↦ X t ω) :=
    (NNReal.continuous_coe.comp continuous_subtype_val).mul (hpath.comp hinv)
  have hall := (TopologicalSpace.denseRange_denseSeq D).equalizer hXc
    ((hc ω).comp continuous_subtype_val) (funext hd)
  have hfun : (fun t ↦ X t ω) = (fun t ↦ W t ω) := by
    funext t; obtain rfl | ht := eq_or_ne t 0
    · exact hzero
    · exact congrFun hall ⟨t, show (0 : ℝ≥0) < t from pos_of_ne_zero ht⟩
  change Continuous (fun t ↦ X t ω); rw [hfun]; exact hc ω

/-- **Sublinear growth of Brownian paths.** Almost surely $B_t/t\to0$ as real time
$t\to\infty$, not just along the integers.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§7.2, proof of Theorem 7.2.6, p. 363](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=371). -/
public theorem IsBrownianReal.ae_div_time_tendsto_zero (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ B t ω / (t : ℝ)) atTop (𝓝 0) := by
  filter_upwards [hB.timeInversion.tendsto_nhds_zero] with ω hω
  have ht := hω.comp (tendsto_inv_atTop_zero (𝕜 := ℝ≥0))
  simpa [Function.comp_def, one_div, div_eq_mul_inv, mul_comm] using ht

/-- **Tail σ-field of a real path on nonnegative time.** An event is in the tail σ-field if
for each $r\ge0$ it is measurable from the coordinates at times $r+u$, $u\ge0$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§7.2, before Theorem 7.2.7, p. 363](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=371). -/
@[expose, instance_reducible] public def realPathTail : MeasurableSpace (ℝ≥0 → ℝ) :=
  ⨅ r : ℝ≥0, MeasurableSpace.comap (fun (b : ℝ≥0 → ℝ) (u : ℝ≥0) ↦ b (r + u)) MeasurableSpace.pi

private lemma tail_factor {A : Set (ℝ≥0 → ℝ)} (hA : MeasurableSet[realPathTail] A) (r : ℝ≥0) :
    ∃ C : Set (ℝ≥0 → ℝ), MeasurableSet C ∧
      (fun (b : ℝ≥0 → ℝ) (u : ℝ≥0) ↦ b (r + u)) ⁻¹' C = A :=
  MeasurableSpace.measurableSet_comap.1 (MeasurableSpace.measurableSet_iInf.1 hA r)

open MathlibExt.Probability.BlumenthalZeroOne in
private lemma tail_trivial (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    {A : Set (ℝ≥0 → ℝ)} (hA : MeasurableSet[realPathTail] A) :
    P {ω | (fun t ↦ B t ω) ∈ A} = 0 ∨ P {ω | (fun t ↦ B t ω) ∈ A} = 1 := by
  let X (t : ℝ≥0) (ω : Ω) := (t : ℝ) * B (1 / t) ω
  have hX : IsBrownianReal X P := hB.timeInversion
  have hXm (t) : Measurable (X t) := measurable_const.mul (hm _)
  let ℱ := naturalFiltration X hXm
  have hproc : IsContinuousIndependentIncrementProcess X ℱ P 0 := by
    refine ⟨(hX.hasLaw_eval 1).isProbabilityMeasure, hX.eval_zero_ae_eq_zero,
      fun _ ↦ measurable_naturalFiltration hXm le_rfl, fun s t hst ↦ ?_, hX.cont⟩
    have h := (hX.toIsPreBrownianReal.indep_natural hXm s t hst.le).symm
    apply indep_of_indep_of_le_left h
    exact iSup₂_le fun u hu ↦ le_iSup₂_of_le (f := fun (j : ℝ≥0) (_ : j ≤ s) ↦
      MeasurableSpace.comap (X j) inferInstance) u hu le_rfl
  apply zero_one_naturalGerm hproc hXm
  change MeasurableSet[⨅ t > (0 : ℝ≥0), ℱ t] _
  simp only [MeasurableSpace.measurableSet_iInf]; intro t ht
  obtain ⟨C, hC, he⟩ := tail_factor hA t⁻¹
  rw [← he]; apply MeasurableSet.preimage hC
  let : MeasurableSpace Ω := ℱ t
  refine measurable_pi_iff.2 fun u ↦ ?_
  let v := t⁻¹ + u
  have hv : 0 < v := add_pos_of_pos_of_nonneg (inv_pos.2 ht) u.2
  have hle : v⁻¹ ≤ t := by
    rw [← inv_inv t, inv_le_inv₀ hv (inv_pos.2 ht)]; exact le_self_add
  have hrec : B v = fun ω ↦ (v : ℝ) * X v⁻¹ ω := by
    funext ω; simp [X, one_div, hv.ne']
  change Measurable (B v); rw [hrec]
  exact measurable_const.mul (measurable_naturalFiltration hXm hle)

private lemma tail_null_translate (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    {A : Set (ℝ≥0 → ℝ)} (hA : MeasurableSet[realPathTail] A)
    (hzero : P {ω | (fun t ↦ B t ω) ∈ A} = 0) (x : ℝ) :
    P {ω | (fun t ↦ x + B t ω) ∈ A} = 0 := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
  obtain ⟨C, hC, he⟩ := tail_factor hA 1
  let D (ω : Ω) (t : ℝ≥0) := B (1 + t) ω - B 1 ω
  let ν := P.map D
  have hD : Measurable D := measurable_pi_iff.2 fun t ↦ (hm _).sub (hm _)
  have hν : HasLaw D ν P := ⟨hD.aemeasurable, rfl⟩
  let K : Set (ℝ × (ℝ≥0 → ℝ)) := (fun (z : ℝ × (ℝ≥0 → ℝ)) t ↦ z.1 + z.2 t) ⁻¹' C
  have hK : MeasurableSet K := hC.preimage (measurable_pi_iff.2 fun t ↦
    measurable_fst.add ((measurable_pi_apply t).comp measurable_snd))
  have hjoint (y : ℝ) : P {ω | (fun t ↦ y + B t ω) ∈ A} = ((gaussianReal y 1).prod ν) K := by
    have hi := (hB.indepFun_shift 1).symm.comp
      (φ := fun f : Set.Iic (1 : ℝ≥0) → ℝ ↦ y + f ⟨1, le_rfl⟩) (ψ := id)
      (measurable_const.add (measurable_pi_apply _)) measurable_id
    have hY : HasLaw (fun ω ↦ y + B 1 ω) (gaussianReal y 1) P := by
      simpa only [zero_add] using gaussianReal_const_add (hB.hasLaw_eval 1) y
    have h := (hi.hasLaw_prod hY hν).measure_eq (p := fun z ↦ z ∈ K) hK
    change P {ω | (y + B 1 ω, D ω) ∈ K} = ((gaussianReal y 1).prod ν) K at h
    rw [← h, ← he]
    congr 1; ext ω
    change (fun t ↦ y + B (1 + t) ω) ∈ C ↔
      (fun t ↦ (y + B 1 ω) + (B (1 + t) ω - B 1 ω)) ∈ C
    simp only [add_assoc, add_sub_cancel]
  have h0 : ((gaussianReal 0 1).prod ν) K = 0 := by
    rw [← hjoint]; simpa only [zero_add] using hzero
  rw [hjoint]
  apply (Measure.AbsolutelyContinuous.prod (ν' := ν) _ Measure.AbsolutelyContinuous.rfl) h0
  exact (gaussianReal_absolutelyContinuous x one_ne_zero).trans
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero)

/-- **Brownian tail zero–one law uniformly over starting points.** For an event $A$ in the
coordinate tail σ-field on real paths, its probability for Brownian motion started at $x$ is
either zero for every $x\in\mathbb R$ or one for every $x\in\mathbb R$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., [§7.2, Theorem 7.2.7, p. 364](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=372). -/
public theorem IsBrownianReal.tail_zero_one_all_starts (hB : IsBrownianReal B P)
    {A : Set (ℝ≥0 → ℝ)} (hA : MeasurableSet[realPathTail] A) :
    (∀ x : ℝ, P {ω | (fun t ↦ x + B t ω) ∈ A} = 0) ∨
      (∀ x : ℝ, P {ω | (fun t ↦ x + B t ω) ∈ A} = 1) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 1).isProbabilityMeasure
  obtain ⟨W, hm, hc, he, hW⟩ := measurable_version hB.toIsPreBrownianReal
  let d := TopologicalSpace.denseSeq ℝ≥0
  have hall : ∀ᵐ ω ∂P, ∀ t, B t ω = W t ω := by
    filter_upwards [ae_all_iff.2 (fun n : ℕ ↦ he (d n)), hB.cont] with ω hd hpath
    exact congrFun ((TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer hpath (hc ω) (funext hd))
  have htransfer (x : ℝ) : P {ω | (fun t ↦ x + B t ω) ∈ A} = P {ω | (fun t ↦ x + W t ω) ∈ A} := by
    apply measure_congr; filter_upwards [hall] with ω hω; simp only [hω]
  obtain ⟨C, hC, hCA⟩ := tail_factor hA 1
  have hAm : MeasurableSet A :=
    hCA ▸ hC.preimage (measurable_pi_iff.2 fun u ↦ measurable_pi_apply _)
  have hw (x : ℝ) : MeasurableSet {ω | (fun t ↦ x + W t ω) ∈ A} :=
    hAm.preimage (measurable_pi_iff.2 fun t ↦ measurable_const.add (hm t))
  rcases tail_trivial hW hm hA with h0 | h1
  · exact Or.inl fun x ↦ (htransfer x).trans (tail_null_translate hW hm hA h0 x)
  · right; intro x; rw [htransfer]
    have h0c : P {ω | (fun t ↦ W t ω) ∈ Aᶜ} = 0 := by
      change P {ω | (fun t ↦ W t ω) ∈ A}ᶜ = 0
      have hw0 := hw 0; simp only [zero_add] at hw0
      rw [measure_compl hw0 (measure_ne_top _ _), h1, measure_univ, tsub_self]
    have hx := tail_null_translate hW hm hA.compl h0c x
    change P {ω | (fun t ↦ x + W t ω) ∈ A}ᶜ = 0 at hx
    simpa only [compl_compl, measure_univ, hx, tsub_zero] using
      (measure_compl (μ := P) (hw x).compl (measure_ne_top _ _))

end ProbabilityTheory
