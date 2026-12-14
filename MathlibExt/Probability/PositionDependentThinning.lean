/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Poisson thinning with a position-dependent retention probability

`MathlibExt.Probability.PoissonPointProcess.thinnedPoissonPointProcess` constructs the law
obtained by retaining points independently with a location-dependent Bernoulli probability.
The proof identifies the marked intensity, restricts to retained marks, and projects the points.

## Main results

* `MathlibExt.Probability.PoissonPointProcess.poissonPointProcess_thinning`: the retained law
  is the Poisson point process with the weighted intensity, and its counts on pairwise disjoint
  measurable sets have the joint product of Poisson laws.

## References

G. Last and M. Penrose, *Lectures on the Poisson Process* (2017), authors' version
of 21 August 2017, Definition 3.1, Proposition 3.5, Definition 5.3, Proposition 5.5, Theorem 5.6,
Definition 5.7 and Corollary 5.9:
https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf.
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat

namespace MathlibExt.Probability.PoissonPointProcess

/-- For a finite intensity `μ₀` with total mass `m = μ₀(E)` and a retention function
`ρ : E → [0, 1]`, the measure on counting measures that is the sum over `n` of `exp(-m) / n!`
times `Measure.bind` of `μ₀ⁿ` with the following pointwise assignment of measures: given points
`x 1, …, x n`, draw independent Bernoulli marks with keep probabilities `ρ (x i)`, and return
the counting measure of the points whose mark is `true`, with multiplicity. For measurable `ρ`,
this is the law of the points of the mixed-binomial Poisson construction retained independently
given their locations, with keep probability `ρ(x)` (Last and Penrose, Definition 5.7). -/
noncomputable def thinnedPoissonPointProcess {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] (ρ : E → unitInterval) : Measure (Measure E) :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (Real.exp (-μ₀.real univ) / n !) •
    (Measure.pi fun _ : Fin n => μ₀).bind fun x =>
      (Measure.pi fun i : Fin n => bernoulliMeasure true false (ρ (x i))).map fun b =>
        ((countingMeasure fun i => (x i, b i)).restrict {z | z.2 = true}).map Prod.fst

private theorem measurable_bernoulli {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f g : X → Y} {p : X → unitInterval} (hf : Measurable f) (hg : Measurable g)
    (hp : Measurable p) : Measurable fun x => bernoulliMeasure (f x) (g x) (p x) := by
  apply Measure.measurable_measure.2
  intro s hs
  simp only [bernoulliMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ hs]
  have hp₁ : Measurable fun x => (unitInterval.toNNReal (p x) : ℝ≥0∞) := by
    exact (unitInterval.toNNReal_continuous.measurable.comp hp).coe_nnreal_ennreal
  have hp₂ : Measurable fun x => (unitInterval.toNNReal (unitInterval.symm (p x)) : ℝ≥0∞) := by
    exact (unitInterval.toNNReal_continuous.measurable.comp
      (unitInterval.continuous_symm.measurable.comp hp)).coe_nnreal_ennreal
  exact (hp₁.mul ((measurable_one.indicator hs).comp hf)).add
    (hp₂.mul ((measurable_one.indicator hs).comp hg))
private theorem measurable_pi_probability {X Y ι : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Fintype ι] (κ : X → ι → Measure Y)
    [∀ x i, IsProbabilityMeasure (κ x i)] (hκ : ∀ i, Measurable fun x => κ x i) :
    Measurable fun x => Measure.pi (κ x) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ =>
    (Measure.measurable_coe (hs i (mem_univ i))).comp (hκ i)
/-
The proof of `lintegral_fin_prod` is adapted from `integral_fin_nat_prod_eq_prod` in
leanprover-community/mathlib4, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Mathlib/MeasureTheory/Integral/Pi.lean.
Copyright (c) 2023 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
private theorem lintegral_fin_prod {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {n : ℕ} (f : Fin n → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin n => μ) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g : E × (Fin n → E) → ℝ≥0∞ := fun z => f 0 z.1 * ∏ i, f i.succ (z.2 i)
    have hg : Measurable g := by fun_prop
    have heq : (fun x : Fin (n + 1) → E => ∏ i, f i (x i)) =
        g ∘ MeasurableEquiv.piFinSuccAbove (fun _ => E) 0 := by
      funext x
      simp [g, Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.zero_succAbove, Fin.tail]
    rw [heq, Function.comp_def, (measurePreserving_piFinSuccAbove (fun _ => μ) 0).lintegral_comp hg]
    change (∫⁻ z : E × (Fin n → E), f 0 z.1 * ∏ i, f i.succ (z.2 i)
      ∂μ.prod (Measure.pi fun _ => μ)) = _
    rw [lintegral_prod_mul (hf 0).aemeasurable
      ((Finset.measurable_prod _ fun (i : Fin n) _ =>
        (hf i.succ).comp (measurable_pi_apply i)) :
        Measurable (fun x : Fin n → E => ∏ i, f i.succ (x i))).aemeasurable]
    rw [ih (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]
private theorem bind_pi {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) [IsFiniteMeasure μ] (κ : E → Measure F)
    [∀ x, IsProbabilityMeasure (κ x)] (hκ : Measurable κ) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ).bind (fun x => Measure.pi fun i => κ (x i)) =
      Measure.pi fun _ : Fin n => μ.bind κ := by
  have hmass : μ.bind κ univ = μ univ := by rw [Measure.bind_apply .univ hκ.aemeasurable]; simp
  let : IsFiniteMeasure (μ.bind κ) := ⟨by rw [hmass]; exact measure_lt_top _ _⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.bind_apply (.univ_pi hs)
    (measurable_pi_probability (fun (x : Fin n → E) i => κ (x i))
      (fun i => hκ.comp (measurable_pi_apply i))).aemeasurable]
  simp only [Measure.pi_pi]
  rw [lintegral_fin_prod μ (fun i x => κ x (s i))
    (fun i => (Measure.measurable_coe (hs i)).comp hκ)]
  exact Finset.prod_congr rfl fun i _ => (Measure.bind_apply (hs i) hκ.aemeasurable).symm
private theorem poisson_restrict {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (s : Set E) (hs : MeasurableSet s) :
    (poissonPointProcess μ).map (fun η => η.restrict s) =
      poissonPointProcess (μ.restrict s) := by
  have hm : Measurable fun η : Measure E => η.restrict s := by
    apply Measure.measurable_measure.2
    intro t ht
    simpa only [Measure.restrict_apply ht] using Measure.measurable_coe (ht.inter hs)
  have h := congrArg (fun ξ : Measure (Unit → Measure E) => ξ.map (Function.eval ()))
    (map_restrict_pi μ (fun _ : Unit => s) (fun _ => hs)
      (by intro i j hij; cases i; cases j; exact (hij rfl).elim))
  rw [Measure.map_map (measurable_pi_apply ()) (Measurable.of_eval fun _ => hm),
    Measure.pi_map_eval] at h
  simpa only [Function.comp_def, Function.eval, Finset.univ_unique, Finset.erase_singleton,
    Finset.prod_empty, one_smul] using h
private theorem marked_tuple_law {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    (μ : Measure E) [IsFiniteMeasure μ] (ρ : E → unitInterval) (hρ : Measurable ρ)
    (n : ℕ) (R : Measure (E × Bool) → G) (hR : Measurable R) :
    (Measure.pi fun _ : Fin n => μ).bind (fun x =>
      (Measure.pi fun i => bernoulliMeasure true false (ρ (x i))).map
        (fun b => R (countingMeasure fun i => (x i, b i)))) =
      ((Measure.pi fun _ : Fin n => μ.bind
        (fun x => bernoulliMeasure (x, true) (x, false) (ρ x))).map countingMeasure).map R := by
  let κ : E → Measure (E × Bool) := fun x => bernoulliMeasure (x, true) (x, false) (ρ x)
  have hκ : Measurable κ :=
    measurable_bernoulli (measurable_id.prodMk measurable_const)
      (measurable_id.prodMk measurable_const) hρ
  have hpiMeasure := measurable_pi_probability (fun (x : Fin n → E) i => κ (x i))
    (fun i => hκ.comp (measurable_pi_apply i))
  have hpair (x : Fin n → E) : Measurable fun (b : Fin n → Bool) i => (x i, b i) :=
    .of_eval fun i => measurable_const.prodMk (measurable_pi_apply i)
  have hpairs (x : Fin n → E) :
      (Measure.pi fun i => bernoulliMeasure true false (ρ (x i))).map
        (fun b i => (x i, b i)) = Measure.pi fun i => κ (x i) := by
    rw [Measure.pi_map_pi (f := fun i b => (x i, b)) (fun i =>
      (measurable_const.prodMk measurable_id).aemeasurable)]
    congr 1
    funext i
    exact map_bernoulliMeasure' true false (measurable_const.prodMk measurable_id) (ρ (x i))
  change _ = ((Measure.pi fun _ : Fin n => μ.bind κ).map countingMeasure).map R
  rw [Measure.map_map hR (measurable_countingMeasure n), ← bind_pi μ κ hκ n,
    Measure.map_bind hpiMeasure.aemeasurable (hR.comp (measurable_countingMeasure n)).aemeasurable]
  apply congrArg (fun k => (Measure.pi fun _ : Fin n => μ).bind k)
  funext x
  rw [← hpairs x, Measure.map_map (hR.comp (measurable_countingMeasure n)) (hpair x)]
  rfl
private theorem marked_intensity {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (ρ : E → unitInterval) (hρ : Measurable ρ) :
    ((μ.bind (fun x => bernoulliMeasure (x, true) (x, false) (ρ x))).restrict
      {z : E × Bool | z.2 = true}).map Prod.fst =
        μ.withDensity (fun x => ENNReal.ofReal (ρ x : ℝ)) := by
  classical
  have hkeep : MeasurableSet {z : E × Bool | z.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  have hκ : Measurable fun x : E => bernoulliMeasure (x, true) (x, false) (ρ x) :=
    measurable_bernoulli (measurable_id.prodMk measurable_const)
      (measurable_id.prodMk measurable_const) hρ
  ext s hs
  have ht := (measurable_fst hs).inter hkeep
  rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
    Measure.bind_apply ht hκ.aemeasurable, withDensity_apply _ hs]
  have hpoint (x : E) :
      bernoulliMeasure (x, true) (x, false) (ρ x)
        (Prod.fst ⁻¹' s ∩ {z : E × Bool | z.2 = true}) =
          s.indicator (fun x => ENNReal.ofReal (ρ x : ℝ)) x := by
    have hval : (unitInterval.toNNReal (ρ x) : ℝ≥0∞) = ENNReal.ofReal (ρ x : ℝ) := by
      rw [← unitInterval.coe_toNNReal (ρ x), ENNReal.ofReal_coe_nnreal]
    rw [bernoulliMeasure_apply _ ht]
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx, hval]
  simp_rw [hpoint]
  exact lintegral_indicator hs _

/-- **Position-dependent thinning.** For an arbitrary measurable space and finite intensity
`μ₀`, independently retaining each point with measurable probability `ρ` yields the Poisson
point process with intensity `μ(A) = ∫⁻ x in A, ρ(x) ∂μ₀`. The input law is the explicit
mixed-binomial construction with a conditional product of Bernoulli marks. The joint count
law on every finite family of pairwise disjoint measurable sets is the product of Poisson
laws with means `μ(A i)`. No positivity of the total intensity is required, and retention
probabilities zero and one are allowed.

Source: G. Last and M. Penrose, *Lectures on the Poisson Process* (2017), authors' version
of 21 August 2017, Definition 3.1, Proposition 3.5, Definition 5.3, Proposition 5.5, Theorem 5.6,
Definition 5.7 and Corollary 5.9:
https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf. -/
public theorem poissonPointProcess_thinning {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] (ρ : E → unitInterval) (hρ : Measurable ρ) :
    let μ := μ₀.withDensity (fun x => ENNReal.ofReal (ρ x : ℝ))
    letI : IsFiniteMeasure μ := isFiniteMeasure_of_le μ₀ (by
      have hle : μ ≤ μ₀.withDensity (1 : E → ℝ≥0∞) :=
        withDensity_mono (Filter.Eventually.of_forall fun x =>
          by simpa using ENNReal.ofReal_le_ofReal (ρ x).property.2)
      simpa only [withDensity_one] using hle)
    thinnedPoissonPointProcess μ₀ ρ = poissonPointProcess μ ∧
      ∀ (ι : Type*) [Fintype ι] (A : ι → Set E),
        (∀ i, MeasurableSet (A i)) → Pairwise (Disjoint on A) →
          (thinnedPoissonPointProcess μ₀ ρ).map (fun η i => η (A i)) =
            Measure.pi fun i =>
              (poissonMeasure (μ (A i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)
    := by
  dsimp only
  let κ : E → Measure (E × Bool) := fun x => bernoulliMeasure (x, true) (x, false) (ρ x)
  have hκ : Measurable κ :=
    measurable_bernoulli (measurable_id.prodMk measurable_const)
      (measurable_id.prodMk measurable_const) hρ
  let ν := μ₀.bind κ
  have hmass : ν univ = μ₀ univ := by
    rw [Measure.bind_apply .univ hκ.aemeasurable]
    simp [κ]
  let : IsFiniteMeasure ν := ⟨by rw [hmass]; exact measure_lt_top _ _⟩
  have hreal : ν.real univ = μ₀.real univ := by
    change (ν univ).toReal = (μ₀ univ).toReal
    rw [hmass]
  let S : Set (E × Bool) := {z | z.2 = true}
  have hS : MeasurableSet S := measurable_snd (measurableSet_singleton true)
  have hr : Measurable fun η : Measure (E × Bool) => η.restrict S := by
    apply Measure.measurable_measure.2
    intro t ht
    simpa only [Measure.restrict_apply ht] using Measure.measurable_coe (ht.inter hS)
  let R : Measure (E × Bool) → Measure E := fun η => (η.restrict S).map Prod.fst
  have hR : Measurable R := (Measure.measurable_map _ measurable_fst).comp hr
  have htarget : (ν.restrict S).map Prod.fst =
      μ₀.withDensity (fun x => ENNReal.ofReal (ρ x : ℝ)) := marked_intensity μ₀ ρ hρ
  let : IsFiniteMeasure (μ₀.withDensity (fun x => ENNReal.ofReal (ρ x : ℝ))) :=
    htarget ▸ inferInstanceAs (IsFiniteMeasure ((ν.restrict S).map Prod.fst))
  have hlaw : thinnedPoissonPointProcess μ₀ ρ = (poissonPointProcess ν).map R := by
    unfold thinnedPoissonPointProcess poissonPointProcess
    rw [Measure.map_sum hR.aemeasurable]
    congr 1
    funext n
    rw [Measure.map_smul _ hR.aemeasurable, hreal]
    exact congrArg (fun ξ => ENNReal.ofReal (Real.exp (-μ₀.real univ) / n !) • ξ)
      (marked_tuple_law μ₀ ρ hρ n R hR)
  have hmain : thinnedPoissonPointProcess μ₀ ρ =
      poissonPointProcess (μ₀.withDensity (fun x => ENNReal.ofReal (ρ x : ℝ))) := by
    rw [hlaw]
    have heq : (poissonPointProcess ν).map R =
        ((poissonPointProcess ν).map (fun η => η.restrict S)).map
          (fun η => η.map Prod.fst) :=
      (Measure.map_map (Measure.measurable_map _ measurable_fst) hr).symm
    rw [heq, poisson_restrict ν S hS, map_map (ν.restrict S) measurable_fst]
    congr 1
  refine ⟨hmain, ?_⟩
  intro ι _ A hA hd
  rw [hmain]
  exact map_apply_pi _ A hA hd

end MathlibExt.Probability.PoissonPointProcess
