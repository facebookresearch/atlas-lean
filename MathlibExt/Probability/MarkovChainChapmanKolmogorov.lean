/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Adapted
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace MathlibExt.Probability.MarkovChainChapmanKolmogorov

/-!
# Chapman–Kolmogorov equations for discrete-time Markov chains

For a discrete-time Markov chain `X` with transition kernel `κ`, the
`n`-step transition probabilities are given by the powers `κ ^ n` of the
kernel. This file derives two consequences of `IsMarkovChain`:

* the conditional form: given the past up to time `m`, the conditional
  probability that `X (m + n)` lies in `B` is `(κ ^ n) (X m) B`;
* the forward (law) form: the law of `X (m + n)` is the law of `X m`
  pushed forward through `κ ^ n`.

## Source

The `IsMarkovChain` definition comes from "Definition (Markov chain,
general)" (Lecture 30/31) in `v1/Atlas/TheoryOfProbability/targets.yaml`
and `v1/Atlas/TheoryOfProbability/code/MarkovChain.lean`. Its fields are
adaptedness and the one-step conditional-indicator identity. The archived
`IsMarkovChain.markov_property` in
`v1/Atlas/TheoryOfProbability/code/MarkovPropertyChain.lean` is a
projection of that one-step field.

The two `n`-step results below are new consequences of this definition.
They do not formalize the separate canonical path-space Markov property
for arbitrary bounded measurable future path functionals.

## Relation to Mathlib

Mathlib provides kernel powers and their composition identities in
`Mathlib.Probability.Kernel.Composition.Comp`. The induction here uses
`ProbabilityTheory.Kernel.pow_succ_apply_eq_lintegral`, measure binding,
and set integrals of conditional expectations. The conditional result
then uses `MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq`.

## Main results

* `IsMarkovChain`: `X` is a Markov chain with transition kernel `κ`
  with respect to the filtration `ℱ` under `μ` (adapted, plus the
  one-step conditional-probability identity).
* `IsMarkovChain.condExp_indicator_eq`: the conditional form above.
* `IsMarkovChain.map_eq_bind_pow`: the forward form above.
-/

/-- **Markov chain with respect to a filtration.** Let $\mu$ be a measure on $\Omega$, let
$(\mathcal{F}_n)_{n \in \mathbb{N}}$ be a filtration on $\Omega$, and let $\kappa$ be a Markov
kernel from a measurable space $S$ to itself. A sequence of random variables
$X_n : \Omega \to S$ is a Markov chain with respect to $(\mathcal{F}_n)$ with transition kernel
$\kappa$ under $\mu$ if it is adapted to $(\mathcal{F}_n)$ and, for every $n \in \mathbb{N}$ and
every measurable $B \subseteq S$,

$$\mathbb{E}_\mu[\mathbf{1}_B(X_{n+1}) \mid \mathcal{F}_n] = \kappa(X_n, B)$$

$\mu$-almost everywhere. This is the standard form
$P(X_{n+1} \in B \mid \mathcal{F}_n) = \kappa(X_n, B)$ of the Markov property. -/
structure IsMarkovChain {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    (X : ℕ → Ω → S) (ℱ : Filtration ℕ m) (κ : Kernel S S)
    [IsMarkovKernel κ] (μ : Measure Ω) : Prop where
  adapted : Adapted ℱ X
  markov_prop : ∀ n : ℕ, ∀ B : Set S, MeasurableSet B →
    μ[(B.indicator (fun _ => (1 : ℝ))) ∘ (X (n + 1)) | ℱ n] =ᵐ[μ]
      fun ω => (κ (X n ω) B).toReal

namespace IsMarkovChain

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → S} {ℱ : Filtration ℕ m} {κ : Kernel S S} [IsMarkovKernel κ]

omit [IsProbabilityMeasure μ] in
/-- Each coordinate of a Markov chain is measurable. -/
private lemma measurable (hMC : IsMarkovChain X ℱ κ μ) (n : ℕ) : Measurable (X n) :=
  hMC.adapted.measurable

/-- Powers of a Markov kernel are Markov kernels. -/
private instance isMarkovKernel_pow (n : ℕ) : IsMarkovKernel (κ ^ n) := by
  induction n with
  | zero =>
    show IsMarkovKernel (Kernel.id : Kernel S S)
    infer_instance
  | succ n ih =>
    show IsMarkovKernel (Kernel.comp (κ ^ n) κ)
    infer_instance

omit [MeasurableSpace S] in
/-- Composing an indicator with a map is the indicator of the preimage. -/
private lemma indicator_comp_preimage {Y : Ω → S} {B : Set S} :
    (B.indicator (fun _ => (1 : ℝ))) ∘ Y =
      Set.indicator (Y ⁻¹' B) (fun _ => (1 : ℝ)) := by
  ext ω
  rw [Function.comp_apply]
  by_cases hω : Y ω ∈ B
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (Set.mem_preimage.mpr hω)]
  · rw [Set.indicator_of_notMem hω,
      Set.indicator_of_notMem (fun h => hω (Set.mem_preimage.mp h))]

omit [IsProbabilityMeasure μ] in
/-- For a measurable `Y : Ω → S` and a measurable `B`, the integral over any set `C` of the
indicator of `B` composed with `Y` is the real-valued mass `μ (C ∩ Y ⁻¹' B)`. -/
private lemma setIntegral_indicator_comp_eq {Y : Ω → S} (hY : Measurable Y)
    {B : Set S} (hB : MeasurableSet B) (C : Set Ω) :
    ∫ ω in C, ((B.indicator (fun _ => (1 : ℝ))) ∘ Y) ω ∂μ = (μ (C ∩ Y ⁻¹' B)).toReal := by
  rw [indicator_comp_preimage, setIntegral_indicator (hY hB)]
  exact MeasureTheory.setIntegral_one_eq_measureReal

/-- One-step form of the transition law, as a measure identity: for `C ∈ ℱ k`,
the mass of `C ∩ {X (k+1) ∈ B}` equals the `κ`-average of `B` over `C`.
This is the set-integral form of the defining `markov_prop`. -/
private lemma measure_inter_preimage_eq_lintegral
    (hMC : IsMarkovChain X ℱ κ μ) (k : ℕ) {B : Set S} (hB : MeasurableSet B)
    {C : Set Ω} (hC : MeasurableSet[ℱ k] C) :
    μ (C ∩ X (k + 1) ⁻¹' B) = ∫⁻ ω in C, κ (X k ω) B ∂μ := by
  have hX_meas : Measurable (X (k + 1)) := hMC.measurable (k + 1)
  have hXk_meas : Measurable (X k) := hMC.measurable k
  have hf_int : Integrable ((B.indicator (fun _ => (1 : ℝ))) ∘ (X (k + 1))) μ := by
    rw [indicator_comp_preimage]
    exact (integrable_const (1 : ℝ)).indicator (hX_meas hB)
  have h_set : ∫ ω in C,
      μ[((B.indicator (fun _ => (1 : ℝ))) ∘ (X (k + 1))) | ℱ k] ω ∂μ =
      ∫ ω in C, ((B.indicator (fun _ => (1 : ℝ))) ∘ (X (k + 1))) ω ∂μ :=
    setIntegral_condExp (ℱ.le k) hf_int hC
  have h_ae' : ∀ᵐ ω ∂μ, ω ∈ C →
      μ[((B.indicator (fun _ => (1 : ℝ))) ∘ (X (k + 1))) | ℱ k] ω =
        (κ (X k ω) B).toReal :=
    (ae_restrict_iff' ((ℱ.le k) C hC)).mp (ae_restrict_of_ae (hMC.markov_prop k B hB))
  rw [setIntegral_congr_ae ((ℱ.le k) C hC) h_ae'] at h_set
  have h_lhs : ∫ ω in C, ((B.indicator (fun _ => (1 : ℝ))) ∘ (X (k + 1))) ω ∂μ =
      (μ (C ∩ X (k + 1) ⁻¹' B)).toReal :=
    setIntegral_indicator_comp_eq hX_meas hB C
  have h_rhs : ∫ ω in C, (κ (X k ω) B).toReal ∂μ =
      (∫⁻ ω in C, κ (X k ω) B ∂μ).toReal :=
    integral_toReal ((Kernel.measurable_coe κ hB).comp hXk_meas).aemeasurable
      (ae_of_all _ fun ω => measure_lt_top _ _)
  rw [h_lhs, h_rhs] at h_set
  have h_fin_lhs : μ (C ∩ X (k + 1) ⁻¹' B) ≠ ⊤ := (measure_lt_top _ _).ne
  have h_fin_rhs : ∫⁻ ω in C, κ (X k ω) B ∂μ ≠ ⊤ :=
    (setLIntegral_lt_top_of_le_nnreal (measure_ne_top μ C)
      ⟨1, fun ω _ => by simpa using prob_le_one⟩).ne
  exact (ENNReal.toReal_eq_toReal_iff' h_fin_lhs h_fin_rhs).mp h_set.symm

omit [IsProbabilityMeasure μ] in
/-- For measurable `Y Z : Ω → S`, any set `C` and any kernel `η`, the law of `Z` under
`μ.restrict C` equals the law of `Y` under `μ.restrict C` bound with `η` if and only if
`μ (C ∩ Z ⁻¹' A) = ∫⁻ ω in C, η (Y ω) A ∂μ` for every measurable `A`. -/
private lemma map_restrict_eq_bind_iff {Y Z : Ω → S} (hY : Measurable Y) (hZ : Measurable Z)
    {C : Set Ω} {η : Kernel S S} :
    (μ.restrict C).map Z = ((μ.restrict C).map Y).bind (fun x => η x) ↔
      ∀ A, MeasurableSet A → μ (C ∩ Z ⁻¹' A) = ∫⁻ ω in C, η (Y ω) A ∂μ := by
  refine Measure.ext_iff.trans (forall₂_congr fun A hA => ?_)
  rw [Measure.map_apply hZ hA, Measure.restrict_apply (hZ hA), Set.inter_comm,
    Measure.bind_apply hA (Kernel.aemeasurable η), lintegral_map (Kernel.measurable_coe η hA) hY]

/-- The `n`-step transition law, as a measure identity: restricting `μ` to
any `C ∈ ℱ m` and pushing forward through `X (m + n)` is the same as
pushing forward through `X m` and then binding with `κ ^ n`. -/
private lemma map_restrict_eq_bind_pow (hMC : IsMarkovChain X ℱ κ μ)
    (n : ℕ) (m : ℕ) {C : Set Ω} (hC : MeasurableSet[ℱ m] C) :
    (μ.restrict C).map (X (m + n)) =
      ((μ.restrict C).map (X m)).bind (fun x => (κ ^ n) x) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.add_zero]
    have h_fun : (fun x => ((κ ^ 0) x : Measure S)) = Measure.dirac := by
      funext x
      show (Kernel.id : Kernel S S) x = Measure.dirac x
      exact Kernel.id_apply x
    rw [h_fun, Measure.bind_dirac]
  | succ n ih =>
    refine (map_restrict_eq_bind_iff (hMC.measurable m) (hMC.measurable _)).2 fun A hA => ?_
    have h_step1 : μ (C ∩ X (m + (n + 1)) ⁻¹' A) =
        ∫⁻ ω in C, κ (X (m + n) ω) A ∂μ :=
      hMC.measure_inter_preimage_eq_lintegral (m + n) hA
        ((ℱ.mono (Nat.le_add_right m n)) C hC)
    have h_step2 : (∫⁻ ω in C, κ (X (m + n) ω) A ∂μ) =
        ∫⁻ y, κ y A ∂(((μ.restrict C).map (X (m + n)))) := by
      rw [lintegral_map (Kernel.measurable_coe κ hA) (hMC.measurable (m + n))]
    have h_step3 : ∫⁻ y, κ y A ∂((μ.restrict C).map (X (m + n))) =
        ∫⁻ y, κ y A ∂(((μ.restrict C).map (X m)).bind (fun x => (κ ^ n) x)) := by
      rw [ih m hC]
    have h_step4 : ∫⁻ y, κ y A ∂(((μ.restrict C).map (X m)).bind (fun x => (κ ^ n) x)) =
        ∫⁻ ω in C, ∫⁻ y, κ y A ∂((κ ^ n) (X m ω)) ∂μ := by
      rw [Measure.lintegral_bind (Kernel.aemeasurable (κ ^ n))
        (Kernel.measurable_coe κ hA).aemeasurable,
        lintegral_map (Measurable.lintegral_kernel (Kernel.measurable_coe κ hA))
          (hMC.measurable m)]
    have h_step5 : (∫⁻ ω in C, ∫⁻ y, κ y A ∂((κ ^ n) (X m ω)) ∂μ) =
        ∫⁻ ω in C, (κ ^ (n + 1)) (X m ω) A ∂μ := by
      apply setLIntegral_congr_fun ((ℱ.le m) C hC)
      intro ω _
      exact (Kernel.pow_succ_apply_eq_lintegral κ n (X m ω) hA).symm
    rw [h_step1, h_step2, h_step3, h_step4, h_step5]

/-- **Chapman–Kolmogorov equations, conditional form.** Let $X = (X_n)_{n \in \mathbb{N}}$ be a
Markov chain with state space $S$, with respect to a filtration $(\mathcal{F}_n)$, with Markov
transition kernel $\kappa$, under a probability measure $\mu$. Then for all $m, n \in \mathbb{N}$
and every measurable $B \subseteq S$,

$$\mathbb{E}_\mu[\mathbf{1}_B(X_{m+n}) \mid \mathcal{F}_m] = \kappa^n(X_m, B)$$

$\mu$-almost everywhere, where $\kappa^n$ is the $n$-fold composition of $\kappa$ (the identity
kernel for $n = 0$). For $n = 1$ this is the defining one-step Markov property. -/
theorem condExp_indicator_eq (hMC : IsMarkovChain X ℱ κ μ)
    (m n : ℕ) {B : Set S} (hB : MeasurableSet B) :
    μ[((B.indicator (fun _ => (1 : ℝ))) ∘ (X (m + n))) | ℱ m] =ᵐ[μ]
      fun ω => ((κ ^ n) (X m ω) B).toReal := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le m) ?_ ?_ ?_ ?_).symm
  · rw [indicator_comp_preimage]
    exact (integrable_const (1 : ℝ)).indicator ((hMC.measurable _) hB)
  · intro s _hs _hμs
    exact (integrable_const (1 : ℝ)).mono'
      (((Kernel.measurable_coe (κ ^ n) hB).comp (hMC.measurable m)).ennreal_toReal
        |>.aestronglyMeasurable.restrict)
      (ae_of_all _ fun ω => by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top
          (prob_le_one (μ := (κ ^ n) (X m ω)) (s := B)))
  · intro s hs _
    have h_lhs : ∫ x in s, ((B.indicator (fun _ => (1 : ℝ))) ∘ (X (m + n))) x ∂μ =
        (μ (s ∩ X (m + n) ⁻¹' B)).toReal :=
      setIntegral_indicator_comp_eq (hMC.measurable _) hB s
    have h_rhs : ∫ x in s, (fun ω => ((κ ^ n) (X m ω) B).toReal) x ∂μ =
        (∫⁻ x in s, (κ ^ n) (X m x) B ∂μ).toReal :=
      integral_toReal ((Kernel.measurable_coe (κ ^ n) hB).comp (hMC.measurable m)).aemeasurable
        (ae_of_all _ fun ω => measure_lt_top _ _)
    have h_key : μ (s ∩ X (m + n) ⁻¹' B) = ∫⁻ x in s, (κ ^ n) (X m x) B ∂μ :=
      (map_restrict_eq_bind_iff (hMC.measurable m) (hMC.measurable _)).1
        (hMC.map_restrict_eq_bind_pow n m hs) B hB
    rw [h_lhs, h_rhs, h_key]
  · have h_meas : Measurable[ℱ m] (fun ω => ((κ ^ n) (X m ω) B).toReal) := by
      have h1 : Measurable (fun x : S => ((κ ^ n) x B).toReal) :=
        (Kernel.measurable_coe (κ ^ n) hB).ennreal_toReal
      exact h1.comp (hMC.adapted m)
    exact h_meas.stronglyMeasurable.aestronglyMeasurable

/-- **Chapman–Kolmogorov equations, forward (law) form.** Let $X = (X_n)_{n \in \mathbb{N}}$ be
a Markov chain with state space $S$, with respect to a filtration, with Markov transition kernel
$\kappa$, under a probability measure $\mu$, and let $\kappa^n$ be the $n$-fold composition of
$\kappa$ (the identity kernel for $n = 0$). Then for all $m, n \in \mathbb{N}$ the law of
$X_{m+n}$ is the law $\nu_m$ of $X_m$ pushed forward through $\kappa^n$: for every measurable
$B \subseteq S$, $\mu(X_{m+n} \in B) = \int_S \kappa^n(x, B) \, d\nu_m(x)$. -/
theorem map_eq_bind_pow (hMC : IsMarkovChain X ℱ κ μ) (m n : ℕ) :
    μ.map (X (m + n)) = (μ.map (X m)).bind (fun x => (κ ^ n) x) := by
  have h := hMC.map_restrict_eq_bind_pow n m MeasurableSet.univ
  rwa [Measure.restrict_univ] at h

end IsMarkovChain

end MathlibExt.Probability.MarkovChainChapmanKolmogorov

end
