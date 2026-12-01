/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file adapt `lean/ComparatorChallenges/LogConcaveQuery.lean`
in openai/math, pinned at 3344da59991ed94f9ba711217b29c1d760badfa6:
lines 12–34 and 40–72 (the model, using Mathlib's native `Measure.tilted` for the same
normalized law, with changes to oracle encapsulation, measurability, and the total variation API).
File author: Anonymous (initial commit adc7f1241b42e322a6451854ab7e4b4c146bf78a).
The source has no separate rights-holder notice.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Tilted
public import MathlibExt.Probability.TotalVariationDistance

/-!
# Adaptive first-order sampling of normalized Gibbs laws

An algorithm chooses its queries and output using its private seed and a fixed-size
transcript. A query fills exactly one slot with a value-gradient pair; the other slots
are unchanged, including the zero padding in all not-yet-written slots. For a fixed
potential the output law is the pushforward of the seed probability measure.

The Gibbs measure is the exponential tilt of Euclidean volume by $-V$. For an
admissible potential, the lower Hessian bound along each ray, together with $V(0)=0$
and $\nabla V(0)=0$, gives $V(x) \ge \|x\|^2/2$. Gaussian domination makes
$\exp(-V)$ integrable, so the tilt is a probability measure.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Probability.LogConcaveFirstOrderSampling

/-- The Euclidean space of query points and outputs in dimension `d`. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An oracle reply is ordered as the potential value, then the gradient. -/
abbrev Reply (d : ℕ) := ℝ × Point d

/-- A transcript with one reply slot per query, in query order. -/
abbrev Transcript (d q : ℕ) := Fin q → Reply d

variable {d : ℕ}

/-- A potential is admissible if it is $C^2$, has value and gradient zero at the origin,
and its Hessian quadratic form lies between those of $I$ and $2I$ everywhere. -/
structure Admissible (V : Point d → ℝ) : Prop where
  smooth : ContDiff ℝ 2 V
  value_zero : V 0 = 0
  gradient_zero : gradient V 0 = 0
  hessian_bounds : ∀ x v : Point d,
    ‖v‖ ^ 2 ≤ inner ℝ v (fderiv ℝ (gradient V) x v) ∧
    inner ℝ v (fderiv ℝ (gradient V) x v) ≤ 2 * ‖v‖ ^ 2

/-- Euclidean volume tilted by `-V`. If `x ↦ Real.exp (-V x)` is integrable with respect to
volume, the tilt is the probability measure with density proportional to $e^{-V(x)}$. This
applies to every admissible potential. If the exponential is not integrable, the tilt is the
zero measure. -/
abbrev gibbsMeasure (V : Point d → ℝ) : Measure (Point d) :=
  Measure.tilted volume (fun x ↦ -V x)

private theorem Admissible.half_norm_sq_le {V : Point d → ℝ} (hV : Admissible V)
    (x : Point d) : (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ V x := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ V) := hV.smooth.fderiv_right (by decide)
  have hgrad : Differentiable ℝ (gradient V) :=
    (InnerProductSpace.toDual ℝ (Point d)).symm.differentiable.comp
      (hfd.differentiable (by decide))
  have hline (t : ℝ) : HasDerivAt (fun u : ℝ ↦ u • x) x t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
  let g (t : ℝ) := inner ℝ (gradient V (t • x)) x - t * ‖x‖ ^ 2
  have hg (t : ℝ) : HasDerivAt g
      (inner ℝ x (fderiv ℝ (gradient V) (t • x) x) - ‖x‖ ^ 2) t := by
    have h := (hgrad (t • x)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have hi : HasDerivAt (fun u ↦ inner ℝ (gradient V (u • x)) x)
        (inner ℝ (fderiv ℝ (gradient V) (t • x) x) x) t := by
      simpa only [Function.comp_apply, inner_zero_right, zero_add]
        using HasDerivAt.inner (𝕜 := ℝ) h (hasDerivAt_const t x)
    rw [real_inner_comm (fderiv ℝ (gradient V) (t • x) x) x, ← one_mul (‖x‖ ^ 2)]
    exact hi.sub ((hasDerivAt_id t).mul_const (‖x‖ ^ 2))
  -- First compare the derivative on the line with t * ‖x‖².
  have hg_mono : Monotone g := monotone_of_deriv_nonneg (fun t ↦ (hg t).differentiableAt)
    (fun t ↦ by rw [(hg t).deriv]; exact sub_nonneg.mpr (hV.hessian_bounds (t • x) x).1)
  have hg_zero : g 0 = 0 := by
    simp only [g, zero_smul, hV.gradient_zero, inner_zero_left, zero_mul, sub_zero]
  let f (t : ℝ) := V (t • x) - (t * t / 2) * ‖x‖ ^ 2
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    have h := (hV.smooth.differentiable (by decide) (t • x)).hasGradientAt.hasFDerivAt
      |>.comp_hasDerivAt t (hline t)
    have hi : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
    have hq : HasDerivAt (fun u : ℝ ↦ (u * u / 2) * ‖x‖ ^ 2) (t * ‖x‖ ^ 2) t := by
      convert ((hi.mul hi).div_const 2).mul_const (‖x‖ ^ 2) using 1
      ring
    exact h.sub hq
  -- Then compare the potential itself with the quadratic on the nonnegative ray.
  have hdiff : Differentiable ℝ f := fun t ↦ (hf t).differentiableAt
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn hdiff.differentiableOn
      (fun t ht ↦ by rw [(hf t).deriv, ← hg_zero]; exact hg_mono (interior_subset ht))
  have h01 := hf_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) (by simp : (1 : ℝ) ∈ Set.Ici 0) zero_le_one
  have h : 0 ≤ V x - (1 / 2 : ℝ) * ‖x‖ ^ 2 := by simpa [f, hV.value_zero] using h01
  exact sub_nonneg.mp h

private theorem integrable_gaussian (d : ℕ) :
    Integrable (fun x : Point d ↦ Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) := by
  let G (x : Fin d → ℝ) := ∏ i, Real.exp (-(1 / 2 : ℝ) * (x i) ^ 2)
  have hG : Integrable G := Integrable.fintype_prod
    (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) (fun _ ↦ integrable_exp_neg_mul_sq (by norm_num))
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hcomp : Integrable (G ∘ e) :=
    ((PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_emb e.measurableEmbedding).2 hG
  have heq : (fun x : Point d ↦ Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) = G ∘ e := by
    funext x
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    rfl
  rwa [heq]

/-- The Gibbs weight of an admissible potential is integrable by domination by
$\exp(-\|x\|^2/2)$ on Euclidean space. -/
theorem Admissible.integrable_exp_neg {V : Point d → ℝ} (hV : Admissible V) :
    Integrable (fun x ↦ Real.exp (-V x)) := by
  refine (integrable_gaussian d).mono' hV.smooth.continuous.neg.rexp.aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul] using neg_le_neg (hV.half_norm_sq_le x)

/-- The Gibbs measure of every admissible potential is a probability measure. -/
theorem Admissible.isProbabilityMeasure_gibbsMeasure {V : Point d → ℝ} (hV : Admissible V) :
    IsProbabilityMeasure (gibbsMeasure V) :=
  isProbabilityMeasure_tilted (μ := (volume : Measure (Point d))) (f := fun x ↦ -V x)
    hV.integrable_exp_neg

/-- The first-order oracle at `x` returns exactly $(V(x), \nabla V(x))$. -/
def firstOrderReply (V : Point d → ℝ) (x : Point d) : Reply d :=
  (V x, gradient V x)

/-- Compute the ordered value-gradient reply at a query point. -/
theorem firstOrderReply_eq (V : Point d → ℝ) (x : Point d) :
    firstOrderReply V x = (V x, gradient V x) := by
  simp only [firstOrderReply]

/-- The first-order reply for an admissible potential is measurable. -/
theorem Admissible.measurable_firstOrderReply {V : Point d → ℝ} (hV : Admissible V) :
    Measurable (firstOrderReply V) := by
  have hgrad : Continuous (gradient V) :=
    (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp
      (hV.smooth.continuous_fderiv (by decide))
  exact hV.smooth.continuous.measurable.prodMk hgrad.measurable

/-- A `q`-query client: each query and the final output are deterministic measurable functions
of the private seed and the transcript supplied to them. -/
structure OracleAlgorithm (Ω : Type*) [MeasurableSpace Ω] (d q : ℕ) where
  query : Fin q → Ω × Transcript d q → Point d
  query_measurable : ∀ i, Measurable (query i)
  output : Ω × Transcript d q → Point d
  output_measurable : Measurable output

namespace OracleAlgorithm

variable {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}

/-- The transcript after up to `n` queries: it starts zero-padded, updates just the next
reply slot at each step, and stops updating once all `q` slots are filled. The runner
receives only the reply function, not the potential itself. -/
def history (A : OracleAlgorithm Ω d q) (oracle : Point d → Reply d) (ω : Ω) :
    ℕ → Transcript d q
  | 0 => 0
  | n + 1 =>
    let h := history A oracle ω n
    if hn : n < q then
      let i : Fin q := ⟨n, hn⟩
      Function.update h i (oracle (A.query i (ω, h)))
    else h

variable (A : OracleAlgorithm Ω d q) (oracle : Point d → Reply d)

/-- The initial transcript has every slot set to zero. -/
@[simp] theorem history_zero (ω : Ω) : A.history oracle ω 0 = 0 := by
  simp only [history]

/-- Within the budget the next query uses the current transcript and writes its reply into
slot `n` alone. -/
theorem history_succ (ω : Ω) {n : ℕ} (hn : n < q) :
    A.history oracle ω (n + 1) =
      Function.update (A.history oracle ω n) ⟨n, hn⟩
        (oracle (A.query ⟨n, hn⟩ (ω, A.history oracle ω n))) := by
  rw [history, dite_eq_left hn]

/-- A slot with index at least `n` is still zero after `n` queries. -/
theorem history_apply_of_le (ω : Ω) {n : ℕ} (i : Fin q) (hi : n ≤ i.val) :
    A.history oracle ω n i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : n < i.val := hi
    have hn : n < q := hlt.trans i.isLt
    rw [A.history_succ oracle ω hn, Function.update_of_ne]
    · exact ih hlt.le
    · exact fun h ↦ hlt.ne (congrArg Fin.val h).symm

/-- For a measurable reply function, the transcript is measurable as a function of the seed. -/
theorem measurable_history (hOracle : Measurable oracle) (n : ℕ) :
    Measurable (fun ω ↦ A.history oracle ω n) := by
  induction n with
  | zero => simpa only [history_zero] using
      (measurable_const : Measurable (fun _ : Ω ↦ (0 : Transcript d q)))
  | succ n ih =>
    by_cases hn : n < q
    · apply Measurable.of_eval
      intro i
      by_cases hi : i = (⟨n, hn⟩ : Fin q)
      · subst i
        simpa only [A.history_succ oracle _ hn, Function.update_self, Function.comp_def, id_eq]
          using hOracle.comp ((A.query_measurable ⟨n, hn⟩).comp (measurable_id.prodMk ih))
      · simpa only [A.history_succ oracle _ hn, Function.update_of_ne hi, Function.comp_def]
          using (measurable_pi_apply i).comp ih
    · simpa only [history, dite_eq_right hn] using ih

/-- Execute exactly `q` queries and apply the output function to the completed transcript. -/
def run (ω : Ω) : Point d := A.output (ω, A.history oracle ω q)

/-- The run equation in terms of the terminal transcript. -/
theorem run_eq (ω : Ω) : A.run oracle ω = A.output (ω, A.history oracle ω q) := by
  simp only [run]

/-- A measurable oracle makes the execution a measurable function of the seed. -/
theorem measurable_run (hOracle : Measurable oracle) : Measurable (A.run oracle) :=
  A.output_measurable.comp (measurable_id.prodMk (A.measurable_history oracle hOracle q))

end OracleAlgorithm

/-- Budget `q` is feasible when a single seed probability space and a single client work for
all admissible potentials in dimension `d`. Each run must be measurable and its output law must
be within event-supremum total variation $1/10$ of that potential's Gibbs probability measure. -/
@[expose] def CanSample (d q : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (A : OracleAlgorithm Ω d q),
    ∀ V : Point d → ℝ, Admissible V →
      Measurable (A.run (firstOrderReply V)) ∧
        TotalVariationDistance.totalVariationDist
          (μ.map (A.run (firstOrderReply V))) (gibbsMeasure V) ≤ 1 / 10

/-- The infimum of the feasible natural budgets in the extended naturals, with empty
infimum equal to infinity. -/
@[expose] def queryComplexity (d : ℕ) : ℕ∞ :=
  ⨅ q : {q : ℕ // CanSample d q}, (q.val : ℕ∞)

end MathlibExt.Probability.LogConcaveFirstOrderSampling
