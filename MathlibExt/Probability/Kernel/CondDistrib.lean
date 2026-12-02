/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Conditional distributions of functions of a pair

Let `X : α → β` and `Y : α → Ω` be random variables, with `Ω` standard Borel, and let
`condDistrib Y X μ` be the conditional distribution of `Y` given `X`. This file proves two facts
about a function `g (X, Y)` of the pair.

* Conditional transfer: given `X = x`, the variable `g (X, Y)` has the law of `g (x, Y')` with
  `Y'` drawn from `condDistrib Y X μ x`, for almost every `x`. Mathlib's
  `ProbabilityTheory.condDistrib_comp` is the case where `g` does not depend on `x`, and
  `ProbabilityTheory.ae_condDistrib_eq_map_of_indepFun` (in
  `MathlibExt/Probability/Statistics/LinearModel/RandomDesign.lean`) the case where `X` and `Y`
  are independent.
* The conditional Lebesgue expectation of a nonnegative `f (X, Y)` given `X` is the integral of
  `f (X, ·)` against `condDistrib Y X μ (X ·)`, with no integrability assumption. This is the
  `ℝ≥0∞`-valued counterpart of Mathlib's
  `ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib`.

## Main results

* `ProbabilityTheory.ae_condDistrib_eq_map_condDistrib`: conditional transfer.
* `ProbabilityTheory.condLExp_prod_ae_eq_lintegral_condDistrib`: conditional Lebesgue expectation
  of a function of the pair.

## References

* S. Boisgérault, T. Romary, E. Chautru and P. Bernard, *Calcul Différentiel, Intégral et
  Stochastique* (CDIS), Mines Paris, chapter Probabilités III, "Espérance conditionnelle d'une
  fonction de variables aléatoires" and "Transfert conditionnel",
  <https://github.com/boisgera/CDIS> at commit `afa15a2`. The course's titles are licensed
  under CC BY-NC-SA 4.0.

The results are adapted from `CDIS.condDistrib_comp_prod_ae_eq` and
`CDIS.condLExp_ae_eq_condLExpGivenFun`, stated there for real `X` and `Y`, in the archived
`Atlas/CDISProbability/Code/ChapterIII/ConditionalLaws.lean` at revision `58bec24aac8a` (see
`docs/provenance/cdis-probability-migration.md`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {α β Ω γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α} [IsFiniteMeasure μ]
  {X : α → β} {Y : α → Ω}

/-- **Conditional transfer.** Let $\mu$ be a finite measure on $\alpha$, let $X : \alpha \to \beta$
and $Y : \alpha \to \Omega$ be almost everywhere measurable, with $\Omega$ a nonempty standard Borel
space, and let $g : \beta \to \Omega \to \gamma$ be jointly measurable, with $\gamma$ a nonempty
standard Borel space. Then for almost every $x$ with respect to the law of $X$, the conditional
distribution of $g(X, Y)$ given $X = x$ is the image of the conditional distribution of $Y$ given
$X = x$ under $g(x, \cdot)$. -/
theorem ae_condDistrib_eq_map_condDistrib [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) {g : β → Ω → γ}
    (hg : Measurable (Function.uncurry g)) :
    ∀ᵐ x ∂μ.map X, condDistrib (fun a ↦ g (X a) (Y a)) X μ x = (condDistrib Y X μ x).map (g x) := by
  set κ := condDistrib Y X μ
  -- the kernel `x ↦ (κ x).map (g x)`
  set T : Kernel β γ := (Kernel.id ×ₖ κ).map (Function.uncurry g) with hTdef
  have hgx : ∀ x, Measurable (g x) := fun x ↦ hg.comp measurable_prodMk_left
  have hT : ∀ x, T x = (κ x).map (g x) := fun x ↦ by
    rw [hTdef, Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hg measurable_prodMk_left]
    rfl
  have : IsMarkovKernel T := Kernel.IsMarkovKernel.map _ hg
  have hm : Measurable fun p : β × Ω ↦ (p.1, Function.uncurry g p) := measurable_fst.prodMk hg
  have hjoint : μ.map (fun a ↦ (X a, g (X a) (Y a))) = μ.map X ⊗ₘ T := by
    rw [show (fun a ↦ (X a, g (X a) (Y a))) =
        (fun p : β × Ω ↦ (p.1, Function.uncurry g p)) ∘ fun a ↦ (X a, Y a) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hX.prodMk hY),
      ← compProd_map_condDistrib hX hY]
    ext S hS
    rw [Measure.map_apply hm hS, Measure.compProd_apply (hm hS), Measure.compProd_apply hS]
    refine lintegral_congr fun x ↦ ?_
    rw [hT, Measure.map_apply (hgx x) (measurable_prodMk_left hS)]
    rfl
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hX
    (hg.comp_aemeasurable (hX.prodMk hY)) hjoint] with x hx
  exact hx.trans (hT x)

/-- **Conditional Lebesgue expectation of a function of a pair.** Let $\mu$ be a finite measure on
$\alpha$, let $X : \alpha \to \beta$ be measurable and $Y : \alpha \to \Omega$ almost everywhere
measurable, with $\Omega$ a nonempty standard Borel space, and let
$f : \beta \times \Omega \to [0, \infty]$ be measurable. Then the conditional Lebesgue expectation
of $f(X, Y)$ given the σ-algebra generated by $X$ is, $\mu$-almost everywhere, the function
$a \mapsto \int f(X(a), y) \, \kappa_{X(a)}(dy)$, where $\kappa$ is the conditional distribution of
$Y$ given $X$. No integrability is assumed: both sides may take the value $\infty$. -/
theorem condLExp_prod_ae_eq_lintegral_condDistrib (hX : Measurable X) (hY : AEMeasurable Y μ)
    {f : β × Ω → ℝ≥0∞} (hf : Measurable f) :
    μ⁻[fun a ↦ f (X a, Y a) | mβ.comap X] =ᵐ[μ]
      fun a ↦ ∫⁻ y, f (X a, y) ∂condDistrib Y X μ (X a) := by
  have hm : mβ.comap X ≤ mα := hX.comap_le
  have hψ : Measurable fun x ↦ ∫⁻ y, f (x, y) ∂condDistrib Y X μ x :=
    hf.lintegral_kernel_prod_right'
  refine (ae_eq_condLExp hm μ _ (hψ.comp (comap_measurable X)) ?_).symm
  -- on `{X ∈ A}`, both sides integrate to `∫_A ∫ f(x, y) κ_x(dy) (law of X)(dx)`
  rintro s ⟨A, hA, rfl⟩
  rw [show (fun x ↦ ∫⁻ y, f (x, y) ∂condDistrib Y X μ x) ∘ X =
      fun a ↦ ∫⁻ y, f (X a, y) ∂condDistrib Y X μ (X a) from rfl, ← setLIntegral_map hA hψ hX]
  have hXY : AEMeasurable (fun a ↦ (X a, Y a)) μ := hX.aemeasurable.prodMk hY
  have hset : X ⁻¹' A = (fun a ↦ (X a, Y a)) ⁻¹' (A ×ˢ univ) := by ext; simp
  have hpair : ∫⁻ a in X ⁻¹' A, f (X a, Y a) ∂μ =
      ∫⁻ p in A ×ˢ univ, f p ∂(μ.map fun a ↦ (X a, Y a)) := by
    rw [Measure.restrict_map_of_aemeasurable hXY (hA.prod MeasurableSet.univ),
      lintegral_map' hf.aemeasurable hXY.restrict, hset]
  rw [hpair, ← compProd_map_condDistrib hX.aemeasurable hY,
    Measure.setLIntegral_compProd hf hA MeasurableSet.univ]
  simp

end ProbabilityTheory
