/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.MeasureTheory.Group.Convolution

/-! # First and second moments of marked count sums -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace ProbabilityTheory

/-- An observable `f` belongs to `L²(μ)`, has integral `a`, and has second raw integral
`v+a²`. When `μ` is a probability law these are precisely its mean `a` and variance `v`.

Sources: standard first and second raw moments; the bundled predicate is defined here. -/
structure HasCountMoments {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℝ)
    (a v : ℝ) : Prop where
  /-- The observable is square integrable under the given measure.

Sources: the definition of `L²`. -/
  mem : MemLp f 2 μ
  /-- The integral of the observable equals `a`.

Sources: the definition of the first moment. -/
  mean_eq : μ[f] = a
  /-- The integral of the square equals `v + a²`.

Sources: the raw second-moment identity for variance. -/
  second_eq : (∫ x, (f x) ^ 2 ∂μ) = v + a ^ 2

namespace HasCountMoments

/-- Mix probability laws using a Markov kernel `K` and a probability measure `μ`. If the
measurable real observable has conditional means `a(x)` and variances `v(x)` and its conditional
raw second moments are integrable, its mixture has mean `m` and variance `w` whenever the
integrated first and second moments equal `m` and `w+m²`.

Sources: derived here from iterated integration and the raw second-moment identity. -/
theorem mixture {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E)
    [IsProbabilityMeasure μ] (K : Kernel E F) [IsMarkovKernel K] {f : F → ℝ} (hf : Measurable f)
    {a v : E → ℝ} {m w : ℝ} (h : ∀ x, HasCountMoments (K x) f (a x) (v x))
    (hb : Integrable (fun x => v x + (a x) ^ 2) μ) (hm : μ[a] = m)
    (hw : (∫ x, v x + (a x) ^ 2 ∂μ) = w + m ^ 2) : HasCountMoments (K ∘ₘ μ) f m w := by
  rw [Measure.comp_eq_comp_const_apply]
  have hs : Integrable (fun z => (f z) ^ 2) ((K ∘ₖ Kernel.const Unit μ) ()) := by
    apply (integrable_comp_iff (hf.pow_const 2).aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun x => (h x).mem.integrable_sq, ?_⟩
    simpa only [Real.norm_eq_abs, abs_sq, (h _).second_eq, Kernel.const_apply] using hb
  have hL := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hs
  refine ⟨hL, ?_, ?_⟩
  · rw [ProbabilityTheory.Kernel.integral_comp (hL.integrable one_le_two)]
    simpa only [Kernel.const_apply, (h _).mean_eq] using hm
  · rw [ProbabilityTheory.Kernel.integral_comp hs]
    simpa only [Kernel.const_apply, (h _).second_eq] using hw

/-- Push a law forward by a measurable map `g`. If the pullback of a measurable real observable
has first two moments `a,v+a²` and is square integrable, the observable has the same moments
and is square integrable under the image law.

Sources: integration against a pushforward measure. -/
theorem image {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E}
    {g : E → F} {f : F → ℝ} {a v : ℝ} (hg : Measurable g) (hf : Measurable f)
    (h : HasCountMoments μ (f ∘ g) a v) : HasCountMoments (μ.map g) f a v := by
  refine ⟨(memLp_map_measure_iff hf.aestronglyMeasurable hg.aemeasurable).2 h.mem, ?_, ?_⟩
  · rw [integral_map hg.aemeasurable hf.aestronglyMeasurable]; exact h.mean_eq
  · rw [integral_map hg.aemeasurable (hf.pow_const 2).aestronglyMeasurable]; exact h.second_eq

/-- For two probability laws on a countable discrete additive monoid and an additive real
observable, convolution adds its means and its variances if both input observables are square
integrable with the indicated moments.

Sources: variance additivity for independent summands. -/
theorem convolution {E : Type*} [AddMonoid E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [Countable E] {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : E →+ ℝ) {a b v w : ℝ} (h : HasCountMoments μ f a v) (k : HasCountMoments ν f b w) :
    HasCountMoments (μ ∗ ν) f (a + b) (v + w) := by
  let X (z : E × E) := f z.1
  let Y (z : E × E) := f z.2
  have hf : Measurable f := measurable_of_countable _
  have hfst := measurePreserving_fst (μ := μ) (ν := ν)
  have hsnd := measurePreserving_snd (μ := μ) (ν := ν)
  have hX : MemLp X 2 (μ.prod ν) := h.mem.comp_measurePreserving hfst
  have hY : MemLp Y 2 (μ.prod ν) := k.mem.comp_measurePreserving hsnd
  have he : (μ.prod ν)[X + Y] = a + b := by
    rw [integral_add' (hX.integrable one_le_two) (hY.integrable one_le_two)]
    exact congrArg₂ (· + ·) ((hfst.hasLaw.integral_comp hf.aestronglyMeasurable).trans h.mean_eq)
      ((hsnd.hasLaw.integral_comp hf.aestronglyMeasurable).trans k.mean_eq)
  have hv := (indepFun_prod (μ := μ) (ν := ν) hf hf).variance_add hX hY
  have hVX : Var[X; μ.prod ν] = v := by
    rw [variance_eq_sub hX]
    change (∫ z : E × E, (f z.1) ^ 2 ∂μ.prod ν) - (∫ z : E × E, f z.1 ∂μ.prod ν) ^ 2 = _
    have hs : (∫ z : E × E, (f z.1) ^ 2 ∂μ.prod ν) = ∫ z, (f z) ^ 2 ∂μ :=
      hfst.hasLaw.integral_comp (hf.pow_const 2).aestronglyMeasurable
    have hm : (∫ z : E × E, f z.1 ∂μ.prod ν) = μ[f] :=
      hfst.hasLaw.integral_comp hf.aestronglyMeasurable
    rw [hs, hm, h.second_eq, h.mean_eq, add_sub_cancel_right]
  have hVY : Var[Y; μ.prod ν] = w := by
    rw [variance_eq_sub hY]
    change (∫ z : E × E, (f z.2) ^ 2 ∂μ.prod ν) - (∫ z : E × E, f z.2 ∂μ.prod ν) ^ 2 = _
    have hs : (∫ z : E × E, (f z.2) ^ 2 ∂μ.prod ν) = ∫ z, (f z) ^ 2 ∂ν :=
      hsnd.hasLaw.integral_comp (hf.pow_const 2).aestronglyMeasurable
    have hm : (∫ z : E × E, f z.2 ∂μ.prod ν) = ν[f] :=
      hsnd.hasLaw.integral_comp hf.aestronglyMeasurable
    rw [hs, hm, k.second_eq, k.mean_eq, add_sub_cancel_right]
  have hz : HasCountMoments (μ.prod ν) (X + Y) (a + b) (v + w) := by
    refine ⟨hX.add hY, he, ?_⟩
    change Var[X + Y; μ.prod ν] = Var[X; μ.prod ν] + Var[Y; μ.prod ν] at hv
    rw [variance_eq_sub (hX.add hY), he, hVX, hVY, sub_eq_iff_eq_add] at hv
    exact hv
  apply image (g := fun z : E × E => z.1 + z.2) (measurable_of_countable _) hf
  have hh : (f ∘ fun z : E × E => z.1 + z.2) = X + Y := by funext z; exact f.map_add _ _
  rwa [hh]

/-- A square-integrable observable under a probability law has its actual expectation and
variance as moment parameters.

Sources: the raw second-moment identity for variance. -/
theorem of_mem {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : MemLp f 2 μ) : HasCountMoments μ f μ[f] (variance f μ) := by
  refine ⟨hf, rfl, ?_⟩
  rw [variance_eq_sub hf, sub_add_cancel]
  rfl

/-- For a square-integrable observable in a probability law, its variance is exactly the second
parameter of `HasCountMoments`.

Sources: the raw second-moment identity for variance. -/
theorem variance_eq {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} {a v : ℝ} (h : HasCountMoments μ f a v) : variance f μ = v := by
  rw [variance_eq_sub h.mem, h.mean_eq]
  change (∫ z, (f z) ^ 2 ∂μ) - a ^ 2 = v
  rw [h.second_eq, add_sub_cancel_right]

/-- Multiplying a square-integrable observable with mean `a` and variance `v` by `b` and adding
`d` under a probability law gives mean `b a + d` and variance `b²v` for any real `b,d`.

Sources: the affine transformation rules for expectation and variance. -/
theorem affine {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} {a v : ℝ} (h : HasCountMoments μ f a v) (b d : ℝ) :
    HasCountMoments μ (fun z => b * f z + d) (b * a + d) (b ^ 2 * v) := by
  have hL : MemLp (fun z => b * f z + d) 2 μ := (h.mem.const_mul b).add (memLp_const d)
  have hm : (∫ z, b * f z + d ∂μ) = b * a + d := by
    rw [integral_add ((h.mem.integrable one_le_two).const_mul b) (integrable_const d),
      integral_const_mul, h.mean_eq, integral_const]; simp
  have hv : variance (fun z => b * f z + d) μ = b ^ 2 * v := by
    rw [variance_add_const (h.mem.const_mul b).aestronglyMeasurable, variance_const_mul,
      h.variance_eq]
  simpa only [hm, hv] using of_mem hL

/-- Law of total variance for a measurable observable in a Markov mixture of a probability law.
If each conditional law has finite moments `(a x,v x)`, the conditional mean has moments `(m,w)`
under the mixing law, and the conditional variance is integrable with integral `b`, then the
mixture has mean `m` and variance `w+b`.

Sources: iterated integration and the law of total variance. -/
theorem totalVariance {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E)
    [IsProbabilityMeasure μ] (K : Kernel E F) [IsMarkovKernel K] {f : F → ℝ} (hf : Measurable f)
    {a v : E → ℝ} {m w b : ℝ} (h : ∀ x, HasCountMoments (K x) f (a x) (v x))
    (hm : HasCountMoments μ a m w) (hv : Integrable v μ) (hb : μ[v] = b) :
    HasCountMoments (K ∘ₘ μ) f m (w + b) := by
  apply mixture μ K hf h (hv.add hm.mem.integrable_sq) hm.mean_eq
  rw [integral_add hv hm.mem.integrable_sq, hb, hm.second_eq]
  ring

end HasCountMoments

/-- The distribution of a sum of `n` independent draws of law `μ` on an additive monoid:
zero draws give the point mass at zero, and adding a draw convolves the preceding law with `μ`.

Sources: the standard convolution construction of the law of independent sums. -/
noncomputable def countSumLaw {E : Type*} [AddMonoid E] [MeasurableSpace E] (μ : Measure E) :
    ℕ → Measure E
  | 0 => Measure.dirac 0
  | n + 1 => countSumLaw μ n ∗ μ

/-- Every finite convolution power of a probability law on a countable discrete additive monoid
is a probability law, including the empty sum.

Sources: normalization of convolution. -/
instance {E : Type*} [AddMonoid E] [MeasurableSpace E] [DiscreteMeasurableSpace E] [Countable E]
    (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (countSumLaw μ n) := by
  induction n with
  | zero => unfold countSumLaw; infer_instance
  | succ n ih => rw [countSumLaw]; infer_instance

/-- For a probability measure on a countable discrete additive monoid, the sum of `n` independent
copies multiplies the mean `a` and variance `v` of a square-integrable additive observable by `n`.

Sources: mean and variance additivity for independent sums. -/
theorem HasCountMoments.countSum {E : Type*} [AddMonoid E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] [Countable E] {μ : Measure E} [IsProbabilityMeasure μ]
    (f : E →+ ℝ) {a v : ℝ} (h : HasCountMoments μ f a v) (n : ℕ) :
    HasCountMoments (countSumLaw μ n) f (n * a) (n * v) := by
  induction n with
  | zero =>
    simp only [countSumLaw, Nat.cast_zero, zero_mul]
    exact ⟨memLp_dirac (by simp), by simp, by simp⟩
  | succ n ih =>
    rw [countSumLaw, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact ih.convolution f h

end ProbabilityTheory
