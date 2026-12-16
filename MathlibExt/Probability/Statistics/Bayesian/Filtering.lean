/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.Posterior
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Bayesian filtering with transition and observation densities

A state's predictive law is obtained by composing the previous filtering law with the
transition kernel. Its density at a state is the integral of the transition density at
that state against the previous law. Multiplication by the likelihood of the new
observation gives the joint density slice; normalization gives the filtering density.
The update is a probability law when the normalizer is finite and nonzero.

The measures used for the state and the observations are parameters, so the same
formulas use sums when those measures are counting measures. Time step `k` carries the
transition from state `k` to state `k + 1` and the observation at state `k + 1`.
The joint law is defined by sampling from these kernels, retaining the full observation
history and the current state. Its factorizations identify the prediction and update kernels
as versions of the conditional laws, and under standard Borel assumptions relate them to
Mathlib's `Measure.condKernel` and `ProbabilityTheory.posterior`.

## References

- [S. Särkkä, *Bayesian Filtering and Smoothing*
  (§§4.1–4.2, Definition 4.1, Properties 4.1–4.2,
  Theorem 4.1, eqs. (4.11)–(4.13))][sarkka2013bayesian]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory.BayesianFiltering

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- For a measurable space $X$, a type $Y$, a measure $\pi$ on $X$, a function
$d : X \times Y \to [0, \infty]$, and a point $y \in Y$, the predictive density at $y$ is
$\int_X d(x, y)\,d\pi(x)$.

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.2, Theorem 4.1, eq. (4.11))][sarkka2013bayesian]. -/
noncomputable def prediction (prior : Measure X) (d : X → Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  ∫⁻ x, d x y ∂prior

/-- For measurable spaces $X$ and $Y$, an s-finite measure $\pi$ on $X$, and a jointly
measurable function $d : X \times Y \to [0, \infty]$, the predictive density
$y \mapsto \int_X d(x, y)\,d\pi(x)$ is measurable. -/
theorem measurable_prediction (prior : Measure X) [SFinite prior] {d : X → Y → ℝ≥0∞}
    (hd : Measurable (Function.uncurry d)) : Measurable (prediction prior d) :=
  hd.lintegral_prod_left

/-- For measurable spaces $X$ and $Y$, s-finite measures $\pi$ on $X$ and $\nu$ on $Y$, and a
jointly measurable function $d : X \times Y \to [0, \infty]$, composing $\pi$ with the kernel
from $X$ to $Y$ having density $d(x, \cdot)$ with respect to $\nu$ yields the measure on $Y$
with density $y \mapsto \int_X d(x, y)\,d\pi(x)$ with respect to $\nu$. -/
theorem comp_withDensity_eq_prediction (prior : Measure X) [SFinite prior]
    (ν : Measure Y) [SFinite ν] {d : X → Y → ℝ≥0∞}
    (hd : Measurable (Function.uncurry d)) :
    (Kernel.const X ν).withDensity d ∘ₘ prior = ν.withDensity (prediction prior d) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), MeasureTheory.withDensity_apply _ hs]
  simp only [Kernel.withDensity_apply' _ hd, Kernel.const_apply, prediction]
  exact lintegral_lintegral_swap hd.aemeasurable

omit [MeasurableSpace Y] in
/-- For a measurable space $X$, a measure $\mu$ on $X$, a type $Y$, a point $y \in Y$, a
measurable function $p : X \to [0, \infty]$, and a function $d : X \times Y \to [0, \infty]$
such that $x \mapsto d(x, y)$ is measurable, the predictive density at $y$ with respect to
$p\,d\mu$ equals $\int_X p(x)\,d(x, y)\,d\mu(x)$. -/
theorem prediction_withDensity (μ : Measure X) {p : X → ℝ≥0∞} (hp : Measurable p)
    {d : X → Y → ℝ≥0∞} (y : Y) (hd : Measurable (fun x => d x y)) :
    prediction (μ.withDensity p) d y = ∫⁻ x, p x * d x y ∂μ := by
  exact lintegral_withDensity_eq_lintegral_mul μ hp hd

/-- A time-varying state-space model on measurable spaces $X$ and $Y$ with respect to
reference measures $\mu$ on $X$ and $\nu$ on $Y$, specified by a measurable prior density
$p_0 : X \to [0, \infty]$ with $\int_X p_0(x)\,d\mu(x) = 1$, jointly measurable transition
densities $q_n : X \times X \to [0, \infty]$ with $\int_X q_n(x, z)\,d\mu(z) = 1$ for all
$n \in \mathbb{N}$ and $x \in X$, and jointly measurable observation densities
$r_n : X \times Y \to [0, \infty]$ with $\int_Y r_n(x, y)\,d\nu(y) = 1$ for all
$n \in \mathbb{N}$ and $x \in X$.

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.1, Definition 4.1)][sarkka2013bayesian]. -/
structure DensityModel (μ : Measure X) (ν : Measure Y) where
  /-- Density of the initial state with respect to $\mu$. -/
  prior : X → ℝ≥0∞
  /-- Transition density $q_n(x, z)$ from state $x$ at step $n$ to state $z$ at step $n + 1$,
  with respect to $\mu$. -/
  transition : ℕ → X → X → ℝ≥0∞
  /-- Observation density $r_n(x, y)$ of measurement $y$ given state $x$ at step $n + 1$,
  with respect to $\nu$. -/
  observation : ℕ → X → Y → ℝ≥0∞
  /-- Measurability of the prior density. -/
  prior_measurable : Measurable prior
  /-- Joint measurability of the transition density at each step $n \in \mathbb{N}$. -/
  transition_measurable : ∀ n, Measurable (Function.uncurry (transition n))
  /-- Joint measurability of the observation density at each step $n \in \mathbb{N}$. -/
  observation_measurable : ∀ n, Measurable (Function.uncurry (observation n))
  /-- Normalization of the prior density: $\int_X p_0(x)\,d\mu(x) = 1$. -/
  prior_mass : ∫⁻ x, prior x ∂μ = 1
  /-- Normalization of every transition row: $\int_X q_n(x, z)\,d\mu(z) = 1$. -/
  transition_mass : ∀ n x, ∫⁻ z, transition n x z ∂μ = 1
  /-- Normalization of every observation row: $\int_Y r_n(x, y)\,d\nu(y) = 1$. -/
  observation_mass : ∀ n x, ∫⁻ y, observation n x y ∂ν = 1

namespace DensityModel

variable {μ : Measure X} {ν : Measure Y} (M : DensityModel μ ν)

/-- The initial state measure $p_0\,d\mu$ of a state-space density model on $(X, \mu)$ and
$(Y, \nu)$.

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.1, Definition 4.1)][sarkka2013bayesian]. -/
noncomputable def priorLaw : Measure X := μ.withDensity M.prior

instance : IsProbabilityMeasure M.priorLaw := by
  constructor
  rw [priorLaw, MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact M.prior_mass

variable [SFinite μ] [SFinite ν]

/-- The transition kernel from $X$ to $X$ at step $n \in \mathbb{N}$ whose row at $x \in X$
has density $z \mapsto q_n(x, z)$ with respect to $\mu$.

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.1, Definition 4.1)][sarkka2013bayesian]. -/
noncomputable def transitionKernel (n : ℕ) : Kernel X X :=
  (Kernel.const X μ).withDensity (M.transition n)

instance (n : ℕ) : IsMarkovKernel (M.transitionKernel n) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [transitionKernel, Kernel.withDensity_apply' _ (M.transition_measurable n),
    Kernel.const_apply, Measure.restrict_univ]
  exact M.transition_mass n x

/-- The observation kernel from $X$ to $Y$ at step $n \in \mathbb{N}$ whose row at $x \in X$
has density $y \mapsto r_n(x, y)$ with respect to $\nu$.

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.1, Definition 4.1)][sarkka2013bayesian]. -/
noncomputable def observationKernel (n : ℕ) : Kernel X Y :=
  (Kernel.const X ν).withDensity (M.observation n)

instance (n : ℕ) : IsMarkovKernel (M.observationKernel n) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [observationKernel, Kernel.withDensity_apply' _ (M.observation_measurable n),
    Kernel.const_apply, Measure.restrict_univ]
  exact M.observation_mass n x

/-- The one-step predicted state measure at step $n \in \mathbb{N}$, obtained by composing a
measure $\pi$ on $X$ with the transition kernel at step $n$.

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.2, Theorem 4.1, eq. (4.11))][sarkka2013bayesian]. -/
noncomputable def predictedLaw (n : ℕ) (prior : Measure X) : Measure X :=
  M.transitionKernel n ∘ₘ prior

instance (n : ℕ) (prior : Measure X) [IsProbabilityMeasure prior] :
    IsProbabilityMeasure (M.predictedLaw n prior) := by
  unfold predictedLaw
  infer_instance

omit [SFinite ν] in
/-- For an s-finite state reference measure $\mu$ on $X$ and an s-finite measure $\pi$ on $X$,
the one-step predicted measure at step $n \in \mathbb{N}$ has density
$z \mapsto \int_X q_n(x, z)\,d\pi(x)$ with respect to $\mu$. -/
theorem predictedLaw_eq_withDensity (n : ℕ) (prior : Measure X) [SFinite prior] :
    M.predictedLaw n prior = μ.withDensity (prediction prior (M.transition n)) :=
  comp_withDensity_eq_prediction prior μ (M.transition_measurable n)

/-- The marginal observation density (normalizing constant) at step $n \in \mathbb{N}$
associated with a predicted measure $\pi$ on $X$, mapping $y \in Y$ to
$\int_X r_n(x, y)\,d\pi(x)$.

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.2, Theorem 4.1, eq. (4.13))][sarkka2013bayesian]. -/
noncomputable def evidence (n : ℕ) (predicted : Measure X) : Y → ℝ≥0∞ :=
  prediction predicted (M.observation n)

/-- The unnormalized state measure $r_n(\cdot, y)\,d\pi$ obtained by weighting a predicted
measure $\pi$ on $X$ by the observation likelihood at step $n \in \mathbb{N}$ and observation
$y \in Y$.

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.2, Theorem 4.1, eq. (4.12))][sarkka2013bayesian]. -/
noncomputable def weightedUpdate (n : ℕ) (predicted : Measure X) (y : Y) : Measure X :=
  predicted.withDensity (fun x => M.observation n x y)

omit [SFinite μ] [SFinite ν] in
/-- For any step $n \in \mathbb{N}$, predicted measure $\pi$ on $X$, and observation $y \in Y$,
the total mass of the unnormalized likelihood-weighted update equals the evidence
$\int_X r_n(x, y)\,d\pi(x)$. -/
theorem weightedUpdate_univ (n : ℕ) (predicted : Measure X) (y : Y) :
    M.weightedUpdate n predicted y Set.univ = M.evidence n predicted y := by
  rw [weightedUpdate, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rfl

/-- The normalized state measure $Z(y)^{-1} \cdot r_n(\cdot, y)\,d\pi$ at step
$n \in \mathbb{N}$ and observation $y \in Y$, where $Z(y) = \int_X r_n(x, y)\,d\pi(x)$ and
extended-nonnegative arithmetic uses $0^{-1} = \infty$, $\infty^{-1} = 0$, and
$0 \cdot \infty = 0$ (so zero or infinite evidence yields the zero measure).

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.2, Theorem 4.1, eq. (4.12))][sarkka2013bayesian]. -/
noncomputable def updatedLaw (n : ℕ) (predicted : Measure X) (y : Y) : Measure X :=
  (M.evidence n predicted y)⁻¹ • M.weightedUpdate n predicted y

omit [SFinite μ] [SFinite ν] in
/-- For any step $n \in \mathbb{N}$, predicted measure $\pi$ on $X$, and observation $y \in Y$,
if the evidence $Z(y) = \int_X r_n(x, y)\,d\pi(x)$ satisfies $Z(y) \neq 0$ and
$Z(y) \neq \infty$, then the updated measure is a probability measure. -/
theorem isProbabilityMeasure_updatedLaw (n : ℕ) (predicted : Measure X) (y : Y)
    (h₀ : M.evidence n predicted y ≠ 0) (hfin : M.evidence n predicted y ≠ ⊤) :
    IsProbabilityMeasure (M.updatedLaw n predicted y) := by
  constructor
  rw [updatedLaw, smul_apply, smul_eq_mul, weightedUpdate_univ]
  exact ENNReal.inv_mul_cancel h₀ hfin

omit [SFinite μ] [SFinite ν] in
/-- For any step $n \in \mathbb{N}$, measurable density $p : X \to [0, \infty]$, and
observation $y \in Y$, the evidence of $p\,d\mu$ at $y$ equals
$\int_X p(x)\,r_n(x, y)\,d\mu(x)$. -/
theorem evidence_withDensity (n : ℕ) {p : X → ℝ≥0∞} (hp : Measurable p) (y : Y) :
    M.evidence n (μ.withDensity p) y = ∫⁻ x, p x * M.observation n x y ∂μ :=
  prediction_withDensity μ hp y (Measurable.of_uncurry_right (M.observation_measurable n))

omit [SFinite μ] [SFinite ν] in
/-- For any step $n \in \mathbb{N}$, measurable density $p : X \to [0, \infty]$, and
observation $y \in Y$, the updated measure of $p\,d\mu$ at $y$ has density
$x \mapsto Z(y)^{-1}(p(x)\,r_n(x, y))$ with respect to $\mu$, where $Z(y)$ is the evidence of
$p\,d\mu$ at $y$ and arithmetic is in $[0, \infty]$. -/
theorem updatedLaw_withDensity (n : ℕ) {p : X → ℝ≥0∞} (hp : Measurable p) (y : Y) :
    M.updatedLaw n (μ.withDensity p) y = μ.withDensity (fun x =>
      (M.evidence n (μ.withDensity p) y)⁻¹ * (p x * M.observation n x y)) := by
  have hl : Measurable (fun x => M.observation n x y) :=
    Measurable.of_uncurry_right (M.observation_measurable n)
  rw [updatedLaw, weightedUpdate, ← withDensity_mul μ hp hl,
    ← withDensity_smul _ (hp.mul hl)]
  rfl

omit [SFinite μ] in
/-- For an s-finite observation reference measure $\nu$ on $Y$ and an s-finite predicted
measure $\pi$ on $X$, composing $\pi$ with the observation kernel at step $n \in \mathbb{N}$
yields the measure on $Y$ with density equal to the evidence
$y \mapsto \int_X r_n(x, y)\,d\pi(x)$ with respect to $\nu$. -/
theorem observationLaw_eq_withDensity (n : ℕ) (predicted : Measure X) [SFinite predicted] :
    M.observationKernel n ∘ₘ predicted = ν.withDensity (M.evidence n predicted) :=
  comp_withDensity_eq_prediction predicted ν (M.observation_measurable n)

omit [SFinite μ] in
/-- For an s-finite observation reference measure $\nu$ on $Y$, an s-finite predicted measure
$\pi$ on $X$, and measurable sets $U \subseteq X$ and $V \subseteq Y$, the composition product
of $\pi$ with the observation kernel at step $n \in \mathbb{N}$ evaluates on $U \times V$ to
the integral over $V$ against $\nu$ of the unnormalized likelihood-weighted update of $U$. -/
theorem joint_apply_prod_eq_lintegral_weightedUpdate (n : ℕ) (predicted : Measure X)
    [SFinite predicted] {U : Set X} {V : Set Y} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (predicted ⊗ₘ M.observationKernel n) (U ×ˢ V) =
      ∫⁻ y in V, M.weightedUpdate n predicted y U ∂ν := by
  rw [Measure.compProd_apply_prod hU hV]
  simp only [observationKernel, Kernel.withDensity_apply' _ (M.observation_measurable n),
    Kernel.const_apply, weightedUpdate, MeasureTheory.withDensity_apply _ hU]
  exact lintegral_lintegral_swap (M.observation_measurable n).aemeasurable

omit [SFinite μ] in
/-- For an s-finite observation reference measure $\nu$ on $Y$, a finite predicted measure
$\pi$ on $X$, and measurable sets $U \subseteq X$ and $V \subseteq Y$, the composition product
of $\pi$ with the observation kernel at step $n \in \mathbb{N}$ evaluates on $U \times V$ to
the integral over $V$, with respect to the marginal observation law of $\pi$, of the updated
measure of $U$. -/
theorem joint_apply_prod_eq_lintegral_updatedLaw (n : ℕ) (predicted : Measure X)
    [IsFiniteMeasure predicted] {U : Set X} {V : Set Y}
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (predicted ⊗ₘ M.observationKernel n) (U ×ˢ V) =
      ∫⁻ y in V, M.updatedLaw n predicted y U ∂(M.observationKernel n ∘ₘ predicted) := by
  have he : Measurable (M.evidence n predicted) :=
    measurable_prediction predicted (M.observation_measurable n)
  have hw : Measurable (fun y => M.weightedUpdate n predicted y U) := by
    simp only [weightedUpdate, MeasureTheory.withDensity_apply _ hU]
    exact (M.observation_measurable n).lintegral_prod_left
  have hg : Measurable (fun y => M.updatedLaw n predicted y U) := by
    simp only [updatedLaw, smul_apply, smul_eq_mul]
    exact he.inv.mul hw
  have hm : (∫⁻ y, M.evidence n predicted y ∂ν) = predicted Set.univ := by
    have h := congrArg (fun m : Measure Y => m Set.univ)
      (M.observationLaw_eq_withDensity n predicted)
    simpa [MeasureTheory.withDensity_apply _ MeasurableSet.univ] using h.symm
  have hfinite : ∀ᵐ y ∂ν, M.evidence n predicted y < ⊤ := ae_lt_top he (by
    rw [hm]
    exact measure_ne_top predicted Set.univ)
  rw [M.joint_apply_prod_eq_lintegral_weightedUpdate n predicted hU hV,
    M.observationLaw_eq_withDensity n predicted, restrict_withDensity hV,
    lintegral_withDensity_eq_lintegral_mul _ he hg]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hfinite] with y hy
  have hmass := M.weightedUpdate_univ n predicted y
  by_cases he0 : M.evidence n predicted y = 0
  · have h0 : M.weightedUpdate n predicted y U = 0 :=
      le_antisymm ((measure_mono (Set.subset_univ U)).trans_eq (hmass.trans he0)) bot_le
    simp [h0, he0]
  · simp only [Pi.mul_apply, updatedLaw, smul_apply, smul_eq_mul, ← mul_assoc]
    rw [ENNReal.mul_inv_cancel he0 hy.ne, one_mul]

section HistoryKernels

variable {H : Type*} [MeasurableSpace H]

omit [SFinite μ] [SFinite ν] in
/-- For a measurable space $H$ and an s-finite kernel $\pi$ from $H$ to $X$, the measurable
kernel from $H \times Y$ to $X$ sending $(h, y)$ to the normalized update of $\pi(h)$ at step
$n \in \mathbb{N}$ and observation $y$.

Source: derived here. -/
noncomputable def updatedKernel (n : ℕ) (π : Kernel H X) [IsSFiniteKernel π] :
    Kernel (H × Y) X where
  toFun hy := M.updatedLaw n (π hy.1) hy.2
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro U hU
    let κ : Kernel (H × Y) X := π.comap Prod.fst measurable_fst
    have hm : Measurable (Function.uncurry (fun (hy : H × Y) x => M.observation n x hy.2)) :=
      (M.observation_measurable n).comp (measurable_snd.prodMk measurable_fst.snd)
    have he := Measurable.lintegral_kernel_prod_right (κ := κ) hm
    have hw := Measurable.setLIntegral_kernel_prod_right (κ := κ) hm hU
    simp only [updatedLaw, weightedUpdate, smul_apply, smul_eq_mul,
      MeasureTheory.withDensity_apply _ hU]
    exact he.inv.mul hw

omit [SFinite μ] [SFinite ν] in
@[simp] theorem updatedKernel_apply (n : ℕ) (π : Kernel H X) [IsSFiniteKernel π]
    (hy : H × Y) : M.updatedKernel n π hy = M.updatedLaw n (π hy.1) hy.2 := rfl

omit [SFinite μ] [SFinite ν] in
instance isFiniteKernel_updatedKernel (n : ℕ) (π : Kernel H X) [IsSFiniteKernel π] :
    IsFiniteKernel (M.updatedKernel n π) := by
  refine ⟨1, ENNReal.one_lt_top, fun hy => ?_⟩
  simp only [updatedKernel_apply, updatedLaw, smul_apply, smul_eq_mul, weightedUpdate_univ]
  let e := M.evidence n (π hy.1) hy.2
  change e⁻¹ * e ≤ 1
  by_cases hz : e = 0
  · simp [hz]
  by_cases ht : e = ⊤
  · simp [ht]
  · rw [ENNReal.inv_mul_cancel hz ht]

omit [SFinite μ] in
/-- For an s-finite observation reference measure $\nu$ on $Y$, a measurable space $H$, a
finite kernel $\pi$ from $H$ to $X$, a step $n \in \mathbb{N}$, and $h \in H$, swapping
coordinates in the composition product of $\pi(h)$ and the observation kernel at step $n$
equals the composition product of the marginal observation law of $\pi(h)$ with the slice at
$h$ of the normalized update kernel of $\pi$. -/
theorem observation_disintegration (n : ℕ) (π : Kernel H X) [IsFiniteKernel π] (h : H) :
    ((π h) ⊗ₘ M.observationKernel n).map Prod.swap =
      (M.observationKernel n ∘ₘ π h) ⊗ₘ
        (M.updatedKernel n π).comap (fun y => (h, y)) measurable_prodMk_left := by
  apply Measure.ext_prod
  intro V U hV hU
  rw [Measure.map_apply measurable_swap (hV.prod hU)]
  have hswap : Prod.swap ⁻¹' (V ×ˢ U) = U ×ˢ V := by
    ext p
    exact and_comm
  rw [hswap, Measure.compProd_apply_prod hV hU]
  exact M.joint_apply_prod_eq_lintegral_updatedLaw n (π h) hU hV

omit [SFinite μ] in
/-- For an s-finite observation reference measure $\nu$ on $Y$, a standard Borel nonempty state
space $X$, a measurable space $H$, a finite kernel $\pi$ from $H$ to $X$, a step
$n \in \mathbb{N}$, and $h \in H$, the slice at $h$ of the normalized update kernel of $\pi$
agrees almost everywhere under the marginal observation law of $\pi(h)$ with the posterior
kernel of the observation kernel at step $n$ with respect to $\pi(h)$. -/
theorem updatedKernel_ae_eq_posterior [StandardBorelSpace X] [Nonempty X]
    (n : ℕ) (π : Kernel H X) [IsFiniteKernel π] (h : H) :
    (M.updatedKernel n π).comap (fun y => (h, y)) measurable_prodMk_left =ᵐ[
      M.observationKernel n ∘ₘ π h]
      (M.observationKernel n)†(π h) :=
  ProbabilityTheory.ae_eq_posterior_of_compProd_eq (M.observation_disintegration n π h).symm

/-- For a measurable space $H$, a step $n \in \mathbb{N}$, and a joint measure on $H \times X$,
the measure on $(H \times Y) \times X$ obtained by drawing an observation $y \in Y$ from the
current state via the observation kernel at step $n$ and adjoining $y$ to the history while
retaining the state.

Source: derived here. -/
noncomputable def appendObservation (n : ℕ) (joint : Measure (H × X)) : Measure ((H × Y) × X) :=
  (joint ⊗ₘ (M.observationKernel n).comap Prod.snd measurable_snd).map
    (fun p => ((p.1.1, p.2), p.1.2))

omit [SFinite μ] in
private theorem observation_kernel_factor (n : ℕ) (π : Kernel H X) [IsFiniteKernel π] :
    (π ⊗ₖ (M.observationKernel n).comap Prod.snd measurable_snd).map Prod.swap =
      (M.observationKernel n ∘ₖ π) ⊗ₖ M.updatedKernel n π := by
  ext h s hs
  rw [Kernel.map_apply _ measurable_swap, Kernel.compProd_apply_eq_compProd_sectR,
    Kernel.compProd_apply_eq_compProd_sectR, Kernel.comp_apply]
  exact congrArg (fun law : Measure (Y × X) => law s) (M.observation_disintegration n π h)

omit [SFinite μ] in
/-- For an s-finite observation reference measure $\nu$ on $Y$, a measurable space $H$, an
s-finite measure $\rho$ on $H$, a finite kernel $\pi$ from $H$ to $X$, and a step
$n \in \mathbb{N}$, adjoining an observation to $\rho \otimes \pi$ equals the composition
product of $\rho \otimes (K_n \circ \pi)$ with the normalized update kernel of $\pi$, where
$K_n$ is the observation kernel at step $n$. -/
theorem appendObservation_compProd (n : ℕ) (ρ : Measure H) [SFinite ρ]
    (π : Kernel H X) [IsFiniteKernel π] :
    M.appendObservation n (ρ ⊗ₘ π) =
      (ρ ⊗ₘ (M.observationKernel n ∘ₖ π)) ⊗ₘ M.updatedKernel n π := by
  let κ := π ⊗ₖ (M.observationKernel n).comap Prod.snd measurable_snd
  let swap : H × (X × Y) → H × (Y × X) := Prod.map id Prod.swap
  let assoc : H × (Y × X) ≃ᵐ (H × Y) × X := MeasurableEquiv.prodAssoc.symm
  let rotate : (H × X) × Y → (H × Y) × X := fun p => ((p.1.1, p.2), p.1.2)
  have hs : Measurable swap := by fun_prop
  have hr : Measurable rotate := by fun_prop
  change ((ρ ⊗ₘ π) ⊗ₘ (M.observationKernel n).comap Prod.snd measurable_snd).map rotate = _
  calc
    _ = ((ρ ⊗ₘ κ).map swap).map assoc := by
      rw [← Measure.compProd_assoc, Measure.map_map hr MeasurableEquiv.prodAssoc.symm.measurable,
        Measure.map_map assoc.measurable hs]
      rfl
    _ = (ρ ⊗ₘ κ.map Prod.swap).map assoc := by
      rw [Measure.compProd_map measurable_swap]
    _ = _ := by
      rw [show κ.map Prod.swap = _ from M.observation_kernel_factor n π]
      exact Measure.compProd_assoc

omit [SFinite μ] in
/-- For an s-finite observation reference measure $\nu$ on $Y$, a measurable space $H$, an
s-finite measure $\rho$ on $H$, a finite kernel $\pi$ from $H$ to $X$, and a step
$n \in \mathbb{N}$, the $(H \times Y)$-marginal of adjoining an observation to $\rho \otimes \pi$
equals $\rho \otimes (K_n \circ \pi)$, where $K_n$ is the observation kernel at step $n$. -/
theorem appendObservation_fst_compProd (n : ℕ) (ρ : Measure H) [SFinite ρ]
    (π : Kernel H X) [IsFiniteKernel π] :
    (M.appendObservation n (ρ ⊗ₘ π)).fst = ρ ⊗ₘ (M.observationKernel n ∘ₖ π) := by
  let κ := π ⊗ₖ (M.observationKernel n).comap Prod.snd measurable_snd
  let rotate : (H × X) × Y → (H × Y) × X := fun p => ((p.1.1, p.2), p.1.2)
  have hr : Measurable rotate := by fun_prop
  have hκ : κ.map Prod.snd = M.observationKernel n ∘ₖ π := by
    ext h V hV
    rw [Kernel.map_apply _ measurable_snd]
    change ((κ h).snd) V = _
    rw [show κ h = (π h) ⊗ₘ M.observationKernel n from
      Kernel.compProd_apply_eq_compProd_sectR _ _ h, Measure.snd_compProd, Kernel.comp_apply]
  change (((ρ ⊗ₘ π) ⊗ₘ (M.observationKernel n).comap Prod.snd measurable_snd).map rotate).map
    Prod.fst = _
  calc
    _ = (ρ ⊗ₘ κ).map (Prod.map id Prod.snd) := by
      rw [← Measure.compProd_assoc, Measure.map_map measurable_fst hr,
        Measure.map_map (measurable_fst.comp hr) MeasurableEquiv.prodAssoc.symm.measurable]
      rfl
    _ = _ := by rw [← Measure.compProd_map measurable_snd, hκ]

/-- For a measurable space $H$, a step $n \in \mathbb{N}$, and a joint measure on $H \times X$,
the measure on $H \times X$ obtained by applying the identity kernel on $H$ in parallel with
the transition kernel at step $n$ on $X$.

Source: derived here. -/
noncomputable def advanceState (n : ℕ) (joint : Measure (H × X)) : Measure (H × X) :=
  (Kernel.id ∥ₖ M.transitionKernel n) ∘ₘ joint

omit [SFinite ν] in
instance (n : ℕ) (joint : Measure (H × X)) [IsProbabilityMeasure joint] :
    IsProbabilityMeasure (M.advanceState n joint) := by
  unfold advanceState
  infer_instance

omit [SFinite ν] in
/-- For an s-finite state reference measure $\mu$ on $X$, a measurable space $H$, a step
$n \in \mathbb{N}$, and a measure on $H \times X$, advancing the state leaves the $H$-marginal
unchanged. -/
theorem advanceState_fst (n : ℕ) (joint : Measure (H × X)) :
    (M.advanceState n joint).fst = joint.fst := by
  ext s hs
  rw [advanceState, Measure.fst_apply hs, Measure.fst_apply hs,
    Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _)]
  calc
    ∫⁻ p, (Kernel.id ∥ₖ M.transitionKernel n) p (Prod.fst ⁻¹' s) ∂joint
      = ∫⁻ p, (Prod.fst ⁻¹' s).indicator (1 : H × X → ℝ≥0∞) p ∂joint := by
          refine lintegral_congr (fun p => ?_)
          have hpre : (Prod.fst ⁻¹' s : Set (H × X)) = s ×ˢ Set.univ := by
            ext q
            simp
          rw [Kernel.parallelComp_apply, hpre, Measure.prod_prod, Kernel.id_apply,
            measure_univ, mul_one, Measure.dirac_apply' _ hs]
          by_cases hp : p.1 ∈ s <;> simp [hp]
    _ = joint (Prod.fst ⁻¹' s) :=
          lintegral_indicator_one (measurable_fst hs)

omit [SFinite ν] in
/-- For an s-finite state reference measure $\mu$ on $X$, a measurable space $H$, a measure
$\rho$ on $H$, an s-finite kernel $\kappa$ from $H$ to $X$, and a step $n \in \mathbb{N}$,
advancing the state on $\rho \otimes \kappa$ equals $\rho \otimes (T_n \circ \kappa)$, where
$T_n$ is the transition kernel at step $n$. -/
theorem advanceState_compProd (n : ℕ) (ρ : Measure H) (κ : Kernel H X)
    [IsSFiniteKernel κ] :
    M.advanceState n (ρ ⊗ₘ κ) = ρ ⊗ₘ (M.transitionKernel n ∘ₖ κ) :=
  Measure.parallelComp_comp_compProd

end HistoryKernels

/-- Given a sequence of observations $(y_k)_{k \in \mathbb{N}}$ in $Y$, the sequence of state
measures on $X$ defined recursively starting from the prior law at $n = 0$ by predicting with
the transition kernel at step $k$ and updating with observation $y_k$ at step $k + 1$.

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.2, Theorem 4.1, eqs. (4.11)–(4.13))][sarkka2013bayesian]. -/
noncomputable def filteringLaw (observed : ℕ → Y) (n : ℕ) : Measure X :=
  Nat.rec M.priorLaw (fun k law => M.updatedLaw k (M.predictedLaw k law) (observed k)) n

omit [SFinite ν] in
/-- For an s-finite state reference measure $\mu$ on $X$ and any observation sequence in $Y$,
the recursive filtering measure at step $0$ equals the initial prior law. -/
@[simp] theorem filteringLaw_zero (observed : ℕ → Y) :
    M.filteringLaw observed 0 = M.priorLaw := rfl

omit [SFinite ν] in
/-- For an s-finite state reference measure $\mu$ on $X$, any observation sequence
$(y_k)_{k \in \mathbb{N}}$ in $Y$, and any $n \in \mathbb{N}$, the recursive filtering measure
at step $n + 1$ equals the normalized update at observation $y_n$ of the one-step prediction of
the filtering measure at step $n$. -/
@[simp] theorem filteringLaw_succ (observed : ℕ → Y) (n : ℕ) :
    M.filteringLaw observed (n + 1) =
      M.updatedLaw n (M.predictedLaw n (M.filteringLaw observed n)) (observed n) := rfl

omit [SFinite ν] in
/-- For an s-finite state reference measure $\mu$ on $X$, an observation sequence
$(y_k)_{k \in \mathbb{N}}$ in $Y$, and $n \in \mathbb{N}$, if the evidence of the step-$n$
predicted filtering measure at $y_n$ is nonzero and finite, then the recursive filtering
measure at step $n + 1$ is a probability measure. -/
theorem isProbabilityMeasure_filteringLaw_succ (observed : ℕ → Y) (n : ℕ)
    (h₀ : M.evidence n (M.predictedLaw n (M.filteringLaw observed n)) (observed n) ≠ 0)
    (hfin : M.evidence n (M.predictedLaw n (M.filteringLaw observed n)) (observed n) ≠ ⊤) :
    IsProbabilityMeasure (M.filteringLaw observed (n + 1)) :=
  M.isProbabilityMeasure_updatedLaw n _ _ h₀ hfin

end DensityModel

/-- A chronological tuple of $n \in \mathbb{N}$ observations in a type $Y$, defined recursively
as the unit type for $n = 0$ and as a pair of a length-$n$ history with the newest observation
for $n + 1$.

Source: derived here. -/
def History.{u} (Y : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => History Y n × Y

instance instMeasurableSpaceHistory (Y : Type*) [MeasurableSpace Y] :
    (n : ℕ) → MeasurableSpace (History Y n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n + 1 => by
    change MeasurableSpace (History Y n × Y)
    letI : MeasurableSpace (History Y n) := instMeasurableSpaceHistory Y n
    exact inferInstance

instance instMeasurableSingletonClassHistory (Y : Type*) [MeasurableSpace Y]
    [MeasurableSingletonClass Y] : (n : ℕ) → MeasurableSingletonClass (History Y n)
  | 0 => inferInstanceAs (MeasurableSingletonClass PUnit)
  | n + 1 => by
    change MeasurableSingletonClass (History Y n × Y)
    let : MeasurableSingletonClass (History Y n) := instMeasurableSingletonClassHistory Y n
    exact inferInstance

/-- The unique observation history of length $0$ in a type $Y$.

Source: derived here. -/
def History.empty (Y : Type*) : History Y 0 := PUnit.unit

/-- The chronological history of length $n \in \mathbb{N}$ formed by the first $n$ terms
$(y_0, \dots, y_{n - 1})$ of a sequence $(y_k)_{k \in \mathbb{N}}$ in a type $Y$.

Source: derived here. -/
def History.ofSequence (observed : ℕ → Y) : (n : ℕ) → History Y n
  | 0 => History.empty Y
  | n + 1 => (ofSequence observed n, observed n)

/-- For a measurable space $Y$ and $n \in \mathbb{N}$, the measurable equivalence identifying
chronological observation histories of length $n$ with functions from $\{0, \dots, n - 1\}$ to
$Y$ by placing each appended observation in the last coordinate.

Source: derived here. -/
def History.measurableEquivFin (Y : Type*) [MeasurableSpace Y] :
    (n : ℕ) → History Y n ≃ᵐ (Fin n → Y)
  | 0 => MeasurableEquiv.ofUniqueOfUnique PUnit (Fin 0 → Y)
  | n + 1 =>
    ((History.measurableEquivFin Y n).prodCongr (MeasurableEquiv.refl Y)).trans
      (MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ => Y) (Fin.last n)).symm)

/-- For a measurable space $Y$, a sequence $(y_k)_{k \in \mathbb{N}}$ in $Y$, $n \in \mathbb{N}$,
and $i \in \{0, \dots, n - 1\}$, the $i$-th coordinate of the finite-sequence representation of
the length-$n$ prefix of $(y_k)$ is $y_i$. -/
theorem History.measurableEquivFin_ofSequence (observed : ℕ → Y) :
    ∀ (n : ℕ) (i : Fin n),
      History.measurableEquivFin Y n (History.ofSequence observed n) i = observed i.val
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (MeasurableEquiv.piFinSuccAbove (fun _ => Y) (Fin.last n)).symm
        (observed n, History.measurableEquivFin Y n (History.ofSequence observed n))
        (Fin.last n) = observed n
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    · change (MeasurableEquiv.piFinSuccAbove (fun _ => Y) (Fin.last n)).symm
        (observed n, History.measurableEquivFin Y n (History.ofSequence observed n))
        j.castSucc = observed j.val
      have hsucc : (Fin.last n).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
      rw [← hsucc]
      simpa [MeasurableEquiv.piFinSuccAbove_symm_apply] using
        History.measurableEquivFin_ofSequence observed n j

namespace DensityModel

variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] (M : DensityModel μ ν)

/-- For s-finite reference measures $\mu$ on $X$ and $\nu$ on $Y$ and a step $n \in \mathbb{N}$,
the joint law on length-$n$ observation histories and states in $X$ generated by starting from
the empty history and prior law and alternating state transitions with observation sampling.

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.1, Definition 4.1, Properties 4.1–4.2)][sarkka2013bayesian]. -/
noncomputable def jointHistory : (n : ℕ) → Measure (History Y n × X) :=
  Nat.rec (motive := fun n => Measure (History Y n × X))
    (Measure.dirac (History.empty Y) ⊗ₘ Kernel.const (History Y 0) M.priorLaw)
    (fun n last => M.appendObservation n (M.advanceState n last))

omit [SFinite μ] in
private theorem isProbabilityMeasure_appendObservation (n : ℕ) {H : Type*} [MeasurableSpace H]
    (joint : Measure (H × X)) [IsProbabilityMeasure joint] :
    IsProbabilityMeasure (M.appendObservation n joint) := by
  unfold appendObservation
  rw [Measure.isProbabilityMeasure_map_iff (by fun_prop)]
  infer_instance

instance isProbabilityMeasure_jointHistory (n : ℕ) : IsProbabilityMeasure (M.jointHistory n) := by
  induction n with
  | zero =>
    change IsProbabilityMeasure (Measure.dirac (History.empty Y) ⊗ₘ
      Kernel.const (History Y 0) M.priorLaw)
    have h₀ : IsProbabilityMeasure (Measure.dirac (History.empty Y)) :=
      ⟨Measure.dirac_apply_of_mem (Set.mem_univ _)⟩
    have hκ : IsMarkovKernel (Kernel.const (History Y 0) M.priorLaw) :=
      ⟨fun _ => by rw [Kernel.const_apply]; infer_instance⟩
    constructor
    rw [Measure.compProd_apply_univ]
    exact h₀.measure_univ
  | succ n ih =>
    change IsProbabilityMeasure (M.appendObservation n (M.advanceState n (M.jointHistory n)))
    have : IsProbabilityMeasure (M.advanceState n (M.jointHistory n)) := by
      unfold advanceState
      infer_instance
    exact M.isProbabilityMeasure_appendObservation n _

/-- For s-finite reference measures $\mu$ on $X$ and $\nu$ on $Y$ and a step $n \in \mathbb{N}$,
the marginal probability law of the first $n$ observations obtained as the first marginal of
the generative joint history-state law.

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.2, Theorem 4.1)][sarkka2013bayesian]. -/
noncomputable def observationHistoryLaw (n : ℕ) : Measure (History Y n) :=
  (M.jointHistory n).fst

instance (n : ℕ) : IsProbabilityMeasure (M.observationHistoryLaw n) := by
  change IsProbabilityMeasure ((M.jointHistory n).map Prod.fst)
  infer_instance

private noncomputable def filterKernelData : (n : ℕ) →
    {κ : Kernel (History Y n) X // IsFiniteKernel κ} :=
  Nat.rec (motive := fun n => {κ : Kernel (History Y n) X // IsFiniteKernel κ})
    ⟨Kernel.const (History Y 0) M.priorLaw, inferInstance⟩
    (fun n last => by
      letI : IsFiniteKernel last.val := last.property
      exact ⟨M.updatedKernel n (M.transitionKernel n ∘ₖ last.val),
        M.isFiniteKernel_updatedKernel n (M.transitionKernel n ∘ₖ last.val)⟩)

/-- For s-finite reference measures $\mu$ on $X$ and $\nu$ on $Y$ and a step $n \in \mathbb{N}$,
the finite kernel from length-$n$ observation histories to $X$ produced by the Bayesian
prediction-update recursion starting from the constant prior kernel, assigning the zero measure
to histories where an update has zero or infinite evidence.

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.2, Theorem 4.1, eqs. (4.10)–(4.13))][sarkka2013bayesian]. -/
@[no_expose] noncomputable def filterKernel (n : ℕ) : Kernel (History Y n) X :=
  (filterKernelData M n).val

instance (n : ℕ) : IsFiniteKernel (M.filterKernel n) := (filterKernelData M n).property

/-- For s-finite reference measures $\mu$ on $X$ and $\nu$ on $Y$ and a step $n \in \mathbb{N}$,
the finite predictive kernel from length-$n$ observation histories to $X$ obtained by composing
the step-$n$ transition kernel with the step-$n$ filtering kernel.

Source: [S. Särkkä, *Bayesian Filtering and Smoothing*
(§4.2, Theorem 4.1, eq. (4.11))][sarkka2013bayesian]. -/
noncomputable def predictKernel (n : ℕ) : Kernel (History Y n) X :=
  M.transitionKernel n ∘ₖ M.filterKernel n

instance (n : ℕ) : IsFiniteKernel (M.predictKernel n) := by
  unfold predictKernel
  infer_instance

omit [SFinite ν] in
@[simp] theorem filterKernel_zero (h : History Y 0) :
    M.filterKernel 0 h = M.priorLaw := by
  unfold filterKernel filterKernelData
  rfl

omit [SFinite ν] in
@[simp] theorem predictKernel_apply (n : ℕ) (h : History Y n) :
    M.predictKernel n h = M.predictedLaw n (M.filterKernel n h) :=
  Kernel.comp_apply _ _ _

omit [SFinite ν] in
@[simp] theorem filterKernel_succ (n : ℕ) (h : History Y n) (y : Y) :
    M.filterKernel (n + 1) (h, y) = M.updatedLaw n (M.predictKernel n h) y := by
  unfold filterKernel filterKernelData predictKernel
  rfl

omit [SFinite ν] in
/-- For an s-finite state reference measure $\mu$ on $X$, an observation sequence
$(y_k)_{k \in \mathbb{N}}$ in $Y$, and $n \in \mathbb{N}$, evaluating the step-$n$ filtering
kernel at the length-$n$ prefix of $(y_k)$ yields the step-$n$ recursive filtering measure. -/
theorem filterKernel_ofSequence (observed : ℕ → Y) (n : ℕ) :
    M.filterKernel n (History.ofSequence observed n) = M.filteringLaw observed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show History.ofSequence observed (n + 1) = (History.ofSequence observed n, observed n)
      from rfl, filterKernel_succ, predictKernel_apply, ih, filteringLaw_succ]

/-- For s-finite reference measures $\mu$ on $X$ and $\nu$ on $Y$ and $n \in \mathbb{N}$, the
generative joint law of the first $n$ observations and the $n$-th state equals the composition
product of the observation-history marginal with the step-$n$ filtering kernel. -/
theorem jointHistory_eq_compProd (n : ℕ) :
    M.jointHistory n = M.observationHistoryLaw n ⊗ₘ M.filterKernel n := by
  induction n with
  | zero =>
    change Measure.dirac (History.empty Y) ⊗ₘ Kernel.const (History Y 0) M.priorLaw =
      (Measure.dirac (History.empty Y) ⊗ₘ Kernel.const (History Y 0) M.priorLaw).fst ⊗ₘ
        Kernel.const (History Y 0) M.priorLaw
    rw [Measure.fst_compProd]
  | succ n ih =>
    have hpred : M.advanceState n (M.jointHistory n) =
        M.observationHistoryLaw n ⊗ₘ M.predictKernel n := by
      rw [ih, M.advanceState_compProd]
      rfl
    have hmarg : M.observationHistoryLaw (n + 1) =
        M.observationHistoryLaw n ⊗ₘ (M.observationKernel n ∘ₖ M.predictKernel n) := by
      change (M.appendObservation n (M.advanceState n (M.jointHistory n))).fst = _
      rw [hpred, M.appendObservation_fst_compProd]
    change M.appendObservation n (M.advanceState n (M.jointHistory n)) = _
    rw [hpred, M.appendObservation_compProd, hmarg]
    rfl

/-- For s-finite reference measures $\mu$ on $X$ and $\nu$ on $Y$ and $n \in \mathbb{N}$,
advancing the state of the step-$n$ generative joint law equals the composition product of the
length-$n$ observation-history marginal with the step-$n$ predictive kernel. -/
theorem predictedHistory_eq_compProd (n : ℕ) :
    M.advanceState n (M.jointHistory n) = M.observationHistoryLaw n ⊗ₘ M.predictKernel n := by
  rw [M.jointHistory_eq_compProd, M.advanceState_compProd]
  rfl

/-- For s-finite reference measures $\mu$ on $X$ and $\nu$ on $Y$, a standard Borel nonempty
state space $X$, and $n \in \mathbb{N}$, the step-$n$ filtering kernel agrees almost everywhere
under the length-$n$ observation-history law with the regular conditional kernel of the
step-$n$ generative joint law. -/
theorem filterKernel_ae_eq_condKernel [StandardBorelSpace X] [Nonempty X] (n : ℕ) :
    M.filterKernel n =ᵐ[M.observationHistoryLaw n] (M.jointHistory n).condKernel :=
  ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (M.filterKernel n)
    (M.jointHistory_eq_compProd n)

/-- For s-finite reference measures $\mu$ on $X$ and $\nu$ on $Y$, a standard Borel nonempty
state space $X$, and $n \in \mathbb{N}$, the step-$n$ predictive kernel agrees almost
everywhere under the length-$n$ observation-history law with the regular conditional kernel of
the state-advanced step-$n$ generative joint law. -/
theorem predictKernel_ae_eq_condKernel [StandardBorelSpace X] [Nonempty X] (n : ℕ) :
    M.predictKernel n =ᵐ[M.observationHistoryLaw n]
      (M.advanceState n (M.jointHistory n)).condKernel := by
  have hfst : (M.advanceState n (M.jointHistory n)).fst = M.observationHistoryLaw n :=
    M.advanceState_fst n (M.jointHistory n)
  rw [← hfst]
  exact ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (M.predictKernel n)
    (by rw [hfst]; exact M.predictedHistory_eq_compProd n)

omit [SFinite ν] in
/-- For an s-finite state reference measure $\mu$ on $X$, a step $n \in \mathbb{N}$, and a
length-$n$ observation history $h$, the step-$n$ predictive kernel at $h$ has density
$z \mapsto \int_X q_n(x, z)\,d\pi_n(h)(x)$ with respect to $\mu$, where $\pi_n(h)$ is the
step-$n$ filtering measure at $h$. -/
theorem predictKernel_eq_withDensity (n : ℕ) (h : History Y n) :
    M.predictKernel n h =
      μ.withDensity (prediction (M.filterKernel n h) (M.transition n)) := by
  rw [predictKernel_apply, M.predictedLaw_eq_withDensity]

omit [SFinite ν] in
/-- For an s-finite state reference measure $\mu$ on $X$, a step $n \in \mathbb{N}$, a
length-$n$ observation history $h$, and a new observation $y \in Y$, the step-$(n + 1)$
filtering kernel at $(h, y)$ has density
$x \mapsto Z_n(h, y)^{-1}\bigl(p_{n + 1 \mid n}(h, x)\,r_n(x, y)\bigr)$ with respect to $\mu$
in $[0, \infty]$, where $p_{n + 1 \mid n}(h, x) = \int_X q_n(z, x)\,d\pi_n(h)(z)$ is the
predictive density and $Z_n(h, y)$ is the evidence of the step-$n$ predictive measure at $h$
evaluated at $y$. -/
theorem filterKernel_succ_eq_withDensity (n : ℕ) (h : History Y n) (y : Y) :
    M.filterKernel (n + 1) (h, y) = μ.withDensity (fun x =>
      (M.evidence n (M.predictKernel n h) y)⁻¹ *
        (prediction (M.filterKernel n h) (M.transition n) x * M.observation n x y)) := by
  rw [filterKernel_succ]
  let p := prediction (M.filterKernel n h) (M.transition n)
  have hp : Measurable p := measurable_prediction _ (M.transition_measurable n)
  have hpred : M.predictKernel n h = μ.withDensity p := M.predictKernel_eq_withDensity n h
  rw [hpred, M.updatedLaw_withDensity n hp y]

/-- For s-finite reference measures $\mu$ on $X$ and $\nu$ on $Y$, a step $n \in \mathbb{N}$, a
length-$n$ observation history $h$, and an observation $y \in Y$, the generative joint laws at
steps $n$ and $n + 1$ and the state-advanced law at step $n$ factor as composition products of
their observation-history marginals with the filtering and predictive kernels; the step-$n$
predictive kernel at $h$ has the Chapman–Kolmogorov density with respect to $\mu$; the
step-$(n + 1)$ filtering kernel at $(h, y)$ has the likelihood-weighted density divided by its
evidence in $[0, \infty]$ with respect to $\mu$; and whenever that evidence is nonzero and
finite, the step-$(n + 1)$ filtering measure at $(h, y)$ is a probability measure. -/
theorem bayesian_filtering_equations (n : ℕ) (h : History Y n) (y : Y) :
    M.jointHistory n = M.observationHistoryLaw n ⊗ₘ M.filterKernel n ∧
    M.advanceState n (M.jointHistory n) = M.observationHistoryLaw n ⊗ₘ M.predictKernel n ∧
    M.jointHistory (n + 1) = M.observationHistoryLaw (n + 1) ⊗ₘ M.filterKernel (n + 1) ∧
    M.predictKernel n h = μ.withDensity (prediction (M.filterKernel n h) (M.transition n)) ∧
    M.filterKernel (n + 1) (h, y) = μ.withDensity (fun x =>
      (M.evidence n (M.predictKernel n h) y)⁻¹ *
        (prediction (M.filterKernel n h) (M.transition n) x * M.observation n x y)) ∧
    (M.evidence n (M.predictKernel n h) y ≠ 0 →
      M.evidence n (M.predictKernel n h) y ≠ ⊤ →
      IsProbabilityMeasure (M.filterKernel (n + 1) (h, y))) := by
  refine ⟨M.jointHistory_eq_compProd n, M.predictedHistory_eq_compProd n,
    M.jointHistory_eq_compProd (n + 1), M.predictKernel_eq_withDensity n h,
    M.filterKernel_succ_eq_withDensity n h y, fun h₀ hfin => ?_⟩
  rw [filterKernel_succ]
  exact M.isProbabilityMeasure_updatedLaw n _ y h₀ hfin

end DensityModel
end ProbabilityTheory.BayesianFiltering
