/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.WithDensity

/-!
# Marginal and conditional densities

Let `μ` and `ν` be s-finite measures on `α` and `β`, and let `f : α × β → ℝ≥0∞` be a density of
the law of a pair `(X, Y)` with respect to `μ.prod ν`. Then `X` has the density
`f_X(x) = ∫ f(x, y) dν(y)` with respect to `μ`, and `Y` has the density `∫ f(x, y) dμ(x)` with
respect to `ν`. Where `0 < f_X(x) < ∞`, the function `y ↦ f(x, y) / f_X(x)` is a probability
density with respect to `ν`, the conditional density of `Y` given `X = x`, and the conditional
distribution of `Y` given `X = x` has this density for almost every `x` with respect to the law of
`X`.

The densities take values in `ℝ≥0∞`. A real density `g` corresponds to `ENNReal.ofReal ∘ g`.

## Main definitions

* `ProbabilityTheory.condDensity ν f x y = f (x, y) / ∫⁻ y', f (x, y') ∂ν`: the conditional density
  of the second coordinate given the first.

## Main results

* `MeasureTheory.Measure.fst_withDensity_prod`, `MeasureTheory.Measure.snd_withDensity_prod`: the
  marginal densities.
* `ProbabilityTheory.lintegral_condDensity`: the conditional density is a probability density where
  `0 < f_X(x) < ∞`.
* `ProbabilityTheory.condDensity_mul_lintegral`: `f(x, y) = f_{Y | X = x}(y) f_X(x)` there.
* `ProbabilityTheory.condDistrib_ae_eq_withDensity_condDensity`: the conditional distribution of `Y`
  given `X = x` has density `condDensity ν f x`, for almost every `x`.
* `ProbabilityTheory.lintegral_comp_eq_lintegral_condDensity`,
  `ProbabilityTheory.integral_comp_eq_integral_condDensity`: the expectation of `g(X, Y)` through
  the conditional density, for nonnegative `g` and for `g(X, Y)` integrable.
* `ProbabilityTheory.ae_lintegral_eq_lintegral_condDensity_mul`: the second marginal density is the
  mixture of the conditional densities, almost everywhere.
* `ProbabilityTheory.indepFun_iff_ae_withDensity_condDensity_eq`,
  `ProbabilityTheory.indepFun_iff_exists_condDensity_ae_eq`: `X` and `Y` are independent if and only
  if the conditional density does not depend on `x`.

## References

* S. Boisgérault, T. Romary, E. Chautru and P. Bernard, *Calcul Différentiel, Intégral et
  Stochastique* (CDIS), Mines Paris, chapter Probabilités II, "Densités marginales", and chapter
  Probabilités III, "Densité conditionnelle", "Formule de balayage conditionnel" and "Critère
  d'indépendance", <https://github.com/boisgera/CDIS> at commit `afa15a2`. The course's titles are
  licensed under CC BY-NC-SA 4.0.

The results are adapted from declarations of the archived
`Atlas/CDISProbability/Code/ChapterIII/Densities.lean` at revision `58bec24aac8a`, stated there for
densities on `ℝ × ℝ` with respect to Lebesgue measure. Most keep their names; the marginal densities
come from `CDIS.map_fst_withDensity` and `CDIS.map_snd_withDensity`, `condDensity_mul_lintegral`
from `CDIS.condDensity_mul_marginalFst`, and the sweeping formula from
`CDIS.ae_marginalSnd_eq_lintegral_condDensity` (see
`docs/provenance/cdis-probability-migration.md`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {f : α × β → ℝ≥0∞}

/-- **First marginal density.** Let $\mu$ and $\nu$ be s-finite measures on $\alpha$ and $\beta$
and let $f : \alpha \times \beta \to [0, \infty]$ be measurable. The first marginal of the measure
with density $f$ with respect to $\mu \otimes \nu$ is the measure with density
$x \mapsto \int f(x, y) \, d\nu(y)$ with respect to $\mu$. -/
theorem fst_withDensity_prod [SFinite μ] [SFinite ν] (hf : Measurable f) :
    ((μ.prod ν).withDensity f).fst = μ.withDensity fun x ↦ ∫⁻ y, f (x, y) ∂ν := by
  ext s hs
  rw [fst_apply hs, withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs,
    show Prod.fst ⁻¹' s = s ×ˢ (univ : Set β) from prod_univ.symm,
    setLIntegral_prod f hf.aemeasurable]
  simp only [restrict_univ]

/-- **Second marginal density.** Let $\mu$ and $\nu$ be s-finite measures on $\alpha$ and $\beta$
and let $f : \alpha \times \beta \to [0, \infty]$ be measurable. The second marginal of the measure
with density $f$ with respect to $\mu \otimes \nu$ is the measure with density
$y \mapsto \int f(x, y) \, d\mu(x)$ with respect to $\nu$. -/
theorem snd_withDensity_prod [SFinite μ] [SFinite ν] (hf : Measurable f) :
    ((μ.prod ν).withDensity f).snd = ν.withDensity fun y ↦ ∫⁻ x, f (x, y) ∂μ := by
  ext t ht
  rw [snd_apply ht, withDensity_apply _ (measurable_snd ht), withDensity_apply _ ht,
    show Prod.snd ⁻¹' t = (univ : Set α) ×ˢ t from univ_prod.symm,
    setLIntegral_prod f hf.aemeasurable, restrict_univ,
    lintegral_lintegral_swap
      (show AEMeasurable (Function.uncurry fun x y ↦ f (x, y)) _ from hf.aemeasurable)]

end MeasureTheory.Measure

namespace ProbabilityTheory

variable {α β : Type*} [MeasurableSpace β] {ν : Measure β} {f : α × β → ℝ≥0∞}

/-- **Conditional density.** For a function $f : \alpha \times \beta \to [0, \infty]$, read as a
joint density with respect to $\mu \otimes \nu$, the conditional density of the second coordinate
given that the first equals $x$ is $y \mapsto f(x, y) / \int f(x, y') \, d\nu(y')$. It is a
probability density with respect to $\nu$ when the denominator is positive and finite
(`lintegral_condDensity`); otherwise its values carry no meaning (they are $0$ when the denominator
is infinite, by the convention $a / \infty = 0$). -/
noncomputable def condDensity (ν : Measure β) (f : α × β → ℝ≥0∞) (x : α) (y : β) : ℝ≥0∞ :=
  f (x, y) / ∫⁻ y', f (x, y') ∂ν

/-- **The conditional density is a probability density.** Let $\nu$ be a measure on $\beta$, let
$f : \alpha \times \beta \to [0, \infty]$ and let $x \in \alpha$ be such that
$0 < \int f(x, y) \, d\nu(y) < \infty$. Then $\int f_{Y | X = x} \, d\nu = 1$, where
$f_{Y | X = x}$ is `condDensity ν f x`. -/
theorem lintegral_condDensity {x : α} (h0 : ∫⁻ y, f (x, y) ∂ν ≠ 0)
    (htop : ∫⁻ y, f (x, y) ∂ν ≠ ∞) : ∫⁻ y, condDensity ν f x y ∂ν = 1 := by
  simp only [condDensity, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 h0)]
  exact ENNReal.mul_inv_cancel h0 htop

/-- **Joint density as conditional times marginal.** Let $\nu$ be a measure on $\beta$, let
$f : \alpha \times \beta \to [0, \infty]$ and let $x \in \alpha$ be such that
$0 < f_X(x) < \infty$, where $f_X(x) = \int f(x, y') \, d\nu(y')$. Then
$f(x, y) = f_{Y | X = x}(y) \, f_X(x)$ for every $y \in \beta$. -/
theorem condDensity_mul_lintegral {x : α} (h0 : ∫⁻ y, f (x, y) ∂ν ≠ 0)
    (htop : ∫⁻ y, f (x, y) ∂ν ≠ ∞) (y : β) :
    condDensity ν f x y * ∫⁻ y', f (x, y') ∂ν = f (x, y) :=
  ENNReal.div_mul_cancel h0 htop

variable [MeasurableSpace α] {μ : Measure α}

/-- The conditional density is jointly measurable when the joint density is measurable and `ν` is
s-finite. -/
theorem measurable_condDensity [SFinite ν] (hf : Measurable f) :
    Measurable (Function.uncurry (condDensity ν f)) :=
  hf.div (hf.lintegral_prod_right'.comp measurable_fst)

/-- **The conditional distribution has the conditional density.** Let $\mu$ and $\nu$ be s-finite
measures on $\alpha$ and $\beta$, with $\beta$ a nonempty standard Borel space, let
$f : \alpha \times \beta \to [0, \infty]$ be measurable, and let $X : \Omega \to \alpha$ and
$Y : \Omega \to \beta$ be random variables on a probability space $(\Omega, P)$ such that the pair
$(X, Y)$ has the law with density $f$ with respect to $\mu \otimes \nu$. Then for almost every $x$
with respect to the law of $X$, the conditional distribution of $Y$ given $X = x$ is the measure
with density $f_{Y | X = x}$ (`condDensity ν f x`) with respect to $\nu$. Almost every such $x$
has $0 < \int f(x, y) \, d\nu(y) < \infty$, so that this density is a probability density. -/
theorem condDistrib_ae_eq_withDensity_condDensity [StandardBorelSpace β] [Nonempty β]
    [SFinite μ] [SFinite ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} (hf : Measurable f)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) ((μ.prod ν).withDensity f) P) :
    ∀ᵐ x ∂P.map X, condDistrib Y X P x = ν.withDensity (condDensity ν f x) := by
  classical
  have hXm : AEMeasurable X P := hXY.aemeasurable.fst
  have hYm : AEMeasurable Y P := hXY.aemeasurable.snd
  set m : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, f (x, y) ∂ν with hmdef
  have hm : Measurable m := hf.lintegral_prod_right'
  -- the points where the conditional density is a probability density
  set G : Set α := {x | m x ≠ 0 ∧ m x ≠ ∞}
  have hG : MeasurableSet G :=
    (hm (measurableSet_singleton 0).compl).inter (hm (measurableSet_singleton ⊤).compl)
  obtain ⟨b₀⟩ := ‹Nonempty β›
  -- a Markov kernel with density `condDensity ν f x` on `G`, and a Dirac mass elsewhere
  set κ : Kernel α β := Kernel.piecewise hG
    (Kernel.withDensity (Kernel.const α ν) (condDensity ν f))
    (Kernel.const α (Measure.dirac b₀)) with hκdef
  have hκG : ∀ x ∈ G, κ x = ν.withDensity (condDensity ν f x) := fun x hx ↦ by
    rw [hκdef, Kernel.piecewise_apply, ite_eq_left hx,
      Kernel.withDensity_apply _ (measurable_condDensity hf), Kernel.const_apply]
  have : IsMarkovKernel κ := ⟨fun x ↦ ⟨by
    by_cases hx : x ∈ G
    · rw [hκG x hx, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_condDensity hx.1 hx.2]
    · rw [hκdef, Kernel.piecewise_apply, ite_eq_right hx, Kernel.const_apply, measure_univ]⟩⟩
  -- the joint density has total mass `1`, so `m < ∞` almost everywhere
  have : IsProbabilityMeasure ((μ.prod ν).withDensity f) := hXY.map_eq ▸ inferInstance
  have h1 : ∫⁻ p, f p ∂(μ.prod ν) = 1 := by
    have h := measure_univ (μ := (μ.prod ν).withDensity f)
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have htop : ∀ᵐ x ∂μ, m x ≠ ∞ := by
    have hint : ∫⁻ x, m x ∂μ ≠ ∞ := by
      rw [hmdef, ← lintegral_prod f hf.aemeasurable, h1]
      exact ENNReal.one_ne_top
    filter_upwards [ae_lt_top hm hint] with x hx using hx.ne
  -- the joint law is the composition-product of the law of `X` with `κ`
  have hjoint : (μ.prod ν).withDensity f = μ.withDensity m ⊗ₘ κ := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.compProd_apply_prod hs ht, withDensity_apply _ (hs.prod ht),
      setLIntegral_prod f hf.aemeasurable,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hm (κ.measurable_coe ht) hs]
    refine setLIntegral_congr_fun_ae hs ?_
    filter_upwards [htop] with x hxtop _
    simp only [Pi.mul_apply]
    by_cases hx0 : m x = 0
    · rw [hx0, zero_mul]
      exact le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq hx0) bot_le
    · rw [hκG x ⟨hx0, hxtop⟩, withDensity_apply _ ht]
      simp only [condDensity, div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hx0), mul_comm (m x), mul_assoc,
        ENNReal.inv_mul_cancel hx0 hxtop, mul_one]
  have hPX : P.map X = μ.withDensity m := by
    rw [← Measure.fst_map_prodMk₀ hXm hYm, hXY.map_eq, Measure.fst_withDensity_prod hf]
  have hcd : condDistrib Y X P =ᵐ[P.map X] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd hXm hYm (by rw [hXY.map_eq, hPX]; exact hjoint)
  have hGae : ∀ᵐ x ∂P.map X, x ∈ G := by
    rw [hPX, ae_withDensity_iff' hm.aemeasurable]
    filter_upwards [htop] with x hx h0 using ⟨h0, hx⟩
  filter_upwards [hcd, hGae] with x hx hxG
  rw [hx, hκG x hxG]

/-- **Sweeping formula for densities.** Let $\mu$ and $\nu$ be s-finite measures on $\alpha$ and
$\beta$ and let $f : \alpha \times \beta \to [0, \infty]$ be a measurable probability density with
respect to $\mu \otimes \nu$. Then for $\nu$-almost every $y$, the second marginal density is a
mixture of the conditional densities:
$\int f(x, y) \, d\mu(x) = \int f_{Y | X = x}(y) f_X(x) \, d\mu(x)$, where
$f_X(x) = \int f(x, y') \, d\nu(y')$ and $f_{Y | X = x}$ is `condDensity ν f x`. -/
theorem ae_lintegral_eq_lintegral_condDensity_mul [SFinite μ] [SFinite ν] (hf : Measurable f)
    (h1 : ∫⁻ p, f p ∂(μ.prod ν) = 1) :
    ∀ᵐ y ∂ν, ∫⁻ x, f (x, y) ∂μ = ∫⁻ x, condDensity ν f x y * ∫⁻ y', f (x, y') ∂ν ∂μ := by
  have hm : Measurable fun x ↦ ∫⁻ y, f (x, y) ∂ν := hf.lintegral_prod_right'
  have htop : ∀ᵐ x ∂μ, ∫⁻ y, f (x, y) ∂ν ≠ ∞ := by
    have hint : ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ ≠ ∞ := by
      rw [← lintegral_prod f hf.aemeasurable, h1]
      exact ENNReal.one_ne_top
    filter_upwards [ae_lt_top hm hint] with x hx using hx.ne
  -- `f = f_{Y | X = x} f_X` almost everywhere, also where `f_X(x) = 0`
  have key : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x, y) = condDensity ν f x y * ∫⁻ y', f (x, y') ∂ν := by
    filter_upwards [htop] with x hxtop
    by_cases hx0 : ∫⁻ y, f (x, y) ∂ν = 0
    · filter_upwards [(lintegral_eq_zero_iff (hf.comp measurable_prodMk_left)).1 hx0] with y hy
      simp only [Function.comp_apply, Pi.zero_apply] at hy
      rw [hy, hx0, mul_zero]
    · exact Filter.Eventually.of_forall fun y ↦ (condDensity_mul_lintegral hx0 hxtop y).symm
  have hmeas : MeasurableSet
      {p : α × β | f (p.1, p.2) = condDensity ν f p.1 p.2 * ∫⁻ y', f (p.1, y') ∂ν} :=
    measurableSet_eq_fun hf ((measurable_condDensity hf).mul (hm.comp measurable_fst))
  filter_upwards [(Measure.ae_ae_comm hmeas).1 key] with y hy
  exact lintegral_congr_ae hy

section Expectation

variable [SFinite μ] [SFinite ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}

omit [SFinite μ] in
/-- **Expectation through the conditional density.** Let $\mu$ be a measure on $\alpha$ and $\nu$
an s-finite measure on $\beta$, let $f : \alpha \times \beta \to [0, \infty]$ be measurable, and let
$X$ and $Y$ be random variables on a probability space $(\Omega, P)$ such that $(X, Y)$ has the law
with density $f$ with respect to $\mu \otimes \nu$. Then for every measurable
$g : \alpha \times \beta \to [0, \infty]$,
$E(g(X, Y)) = \int \left(\int g(x, y) f_{Y | X = x}(y) \, d\nu(y)\right) f_X(x) \, d\mu(x)$,
where $f_X(x) = \int f(x, y) \, d\nu(y)$ and $f_{Y | X = x}$ is `condDensity ν f x`. -/
theorem lintegral_comp_eq_lintegral_condDensity (hf : Measurable f)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) ((μ.prod ν).withDensity f) P) {g : α × β → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, g (X ω, Y ω) ∂P =
      ∫⁻ x, (∫⁻ y, g (x, y) * condDensity ν f x y ∂ν) * ∫⁻ y, f (x, y) ∂ν ∂μ := by
  have hm : Measurable fun x ↦ ∫⁻ y, f (x, y) ∂ν := hf.lintegral_prod_right'
  have : IsProbabilityMeasure ((μ.prod ν).withDensity f) := hXY.map_eq ▸ inferInstance
  have h1 : ∫⁻ p, f p ∂(μ.prod ν) = 1 := by
    have h := measure_univ (μ := (μ.prod ν).withDensity f)
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have htop : ∀ᵐ x ∂μ, ∫⁻ y, f (x, y) ∂ν ≠ ∞ := by
    have hint : ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ ≠ ∞ := by
      rw [← lintegral_prod f hf.aemeasurable, h1]
      exact ENNReal.one_ne_top
    filter_upwards [ae_lt_top hm hint] with x hx using hx.ne
  -- Tonelli on the joint density, then `f = f_{Y | X = x} f_X` for almost every `x`
  rw [← lintegral_map' hg.aemeasurable hXY.aemeasurable, hXY.map_eq,
    lintegral_withDensity_eq_lintegral_mul _ hf hg, lintegral_prod _ (hf.mul hg).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [htop] with x hxtop
  by_cases hx0 : ∫⁻ y, f (x, y) ∂ν = 0
  · rw [hx0, mul_zero]
    have hz := (lintegral_eq_zero_iff (hf.comp measurable_prodMk_left)).1 hx0
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hz] with y hy
    simp only [Function.comp_apply, Pi.zero_apply] at hy
    simp [hy]
  · rw [← lintegral_mul_const' _ _ hxtop]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply]
    rw [mul_assoc, condDensity_mul_lintegral hx0 hxtop, mul_comm]

/-- **Expectation through the conditional density, integrable case.** Let $\mu$ and $\nu$ be
s-finite measures on $\alpha$ and $\beta$, let $f : \alpha \times \beta \to [0, \infty]$ be
measurable, and let $X$ and $Y$ be random variables on a probability space $(\Omega, P)$ such that
$(X, Y)$ has the law with density $f$ with respect to $\mu \otimes \nu$. Then for every measurable
$g : \alpha \times \beta \to \mathbb{R}$ such that $g(X, Y)$ is integrable,
$E(g(X, Y)) = \int \left(\int g(x, y) f_{Y | X = x}(y) \, d\nu(y)\right) f_X(x) \, d\mu(x)$,
with $f_X(x) = \int f(x, y) \, d\nu(y)$ and $f_{Y | X = x}$ = `condDensity ν f x` read as real
numbers. -/
theorem integral_comp_eq_integral_condDensity (hf : Measurable f)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) ((μ.prod ν).withDensity f) P) {g : α × β → ℝ}
    (hg : Measurable g) (hint : Integrable (fun ω ↦ g (X ω, Y ω)) P) :
    ∫ ω, g (X ω, Y ω) ∂P =
      ∫ x, (∫ y, g (x, y) * (condDensity ν f x y).toReal ∂ν) *
        (∫⁻ y, f (x, y) ∂ν).toReal ∂μ := by
  have hm : Measurable fun x ↦ ∫⁻ y, f (x, y) ∂ν := hf.lintegral_prod_right'
  have : IsProbabilityMeasure ((μ.prod ν).withDensity f) := hXY.map_eq ▸ inferInstance
  have h1 : ∫⁻ p, f p ∂(μ.prod ν) = 1 := by
    have h := measure_univ (μ := (μ.prod ν).withDensity f)
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hflt : ∀ᵐ z ∂(μ.prod ν), f z < ∞ :=
    ae_lt_top hf (by rw [h1]; exact ENNReal.one_ne_top)
  have htop : ∀ᵐ x ∂μ, ∫⁻ y, f (x, y) ∂ν ≠ ∞ := by
    have hint' : ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ ≠ ∞ := by
      rw [← lintegral_prod f hf.aemeasurable, h1]
      exact ENNReal.one_ne_top
    filter_upwards [ae_lt_top hm hint'] with x hx using hx.ne
  have hgi : Integrable g ((μ.prod ν).withDensity f) := by
    rw [← hXY.map_eq]
    exact (integrable_map_measure hg.aestronglyMeasurable hXY.aemeasurable).2 hint
  have hFi : Integrable (fun z ↦ (f z).toReal * g z) (μ.prod ν) := by
    simpa only [smul_eq_mul] using (integrable_withDensity_iff_integrable_smul' hf hflt).1 hgi
  -- Fubini on the joint density, then `f = f_{Y | X = x} f_X` for almost every `x`
  rw [← integral_map hXY.aemeasurable hg.aestronglyMeasurable, hXY.map_eq,
    integral_withDensity_eq_integral_toReal_smul hf hflt]
  simp_rw [smul_eq_mul]
  rw [integral_prod _ hFi]
  refine integral_congr_ae ?_
  filter_upwards [htop] with x hxtop
  by_cases hx0 : ∫⁻ y, f (x, y) ∂ν = 0
  · rw [hx0, ENNReal.toReal_zero, mul_zero]
    have hz := (lintegral_eq_zero_iff (hf.comp measurable_prodMk_left)).1 hx0
    refine (integral_congr_ae ?_).trans (integral_zero β ℝ)
    filter_upwards [hz] with y hy
    simp only [Function.comp_apply, Pi.zero_apply] at hy
    simp [hy]
  · have hc : (∫⁻ y, f (x, y) ∂ν).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hx0, hxtop⟩
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [condDensity, ENNReal.toReal_div]
    rw [mul_assoc, div_mul_cancel₀ _ hc, mul_comm]

end Expectation

section Pair

variable [StandardBorelSpace β] [Nonempty β] [SFinite μ] [SFinite ν] {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}

/-- **Independence criterion for densities.** Let $\mu$ and $\nu$ be s-finite measures on
$\alpha$ and $\beta$, with $\beta$ a nonempty standard Borel space, let
$f : \alpha \times \beta \to [0, \infty]$ be measurable, and let $X$ and $Y$ be random variables on
a probability space $(\Omega, P)$ such that $(X, Y)$ has the law with density $f$ with respect to
$\mu \otimes \nu$. Then $X$ and $Y$ are independent if and only if, for almost every $x$ with
respect to the law of $X$, the measure with density $f_{Y | X = x}$ (`condDensity ν f x`) with
respect to $\nu$ is the law of $Y$, the measure with density $y \mapsto \int f(x', y) \, d\mu(x')$.
-/
theorem indepFun_iff_ae_withDensity_condDensity_eq (hf : Measurable f)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) ((μ.prod ν).withDensity f) P) :
    IndepFun X Y P ↔ ∀ᵐ x ∂P.map X,
      ν.withDensity (condDensity ν f x) = ν.withDensity fun y ↦ ∫⁻ x', f (x', y) ∂μ := by
  have hXm := hXY.aemeasurable.fst
  have hYm := hXY.aemeasurable.snd
  have hPY : P.map Y = ν.withDensity fun y ↦ ∫⁻ x', f (x', y) ∂μ := by
    rw [← Measure.snd_map_prodMk₀ hXm hYm, hXY.map_eq, Measure.snd_withDensity_prod hf]
  have hcd := condDistrib_ae_eq_withDensity_condDensity hf hXY
  -- independence means that the conditional distribution is the law of `Y`
  have key : IndepFun X Y P ↔ condDistrib Y X P =ᵐ[P.map X] Kernel.const α (P.map Y) := by
    rw [condDistrib_ae_eq_iff_measure_eq_compProd hXm hYm, Measure.compProd_const,
      indepFun_iff_map_prod_eq_prod_map_map hXm hYm]
  rw [key, ← hPY]
  constructor
  · intro h
    filter_upwards [h, hcd] with x h1 h2
    rw [← h2, h1, Kernel.const_apply]
  · intro h
    filter_upwards [h, hcd] with x h1 h2
    rw [h2, h1, Kernel.const_apply]

/-- **Independence criterion for densities, with one conditional density.** Let $\mu$ and $\nu$ be
s-finite measures on $\alpha$ and $\beta$, with $\nu$ σ-finite and $\beta$ a nonempty standard Borel
space, let $f : \alpha \times \beta \to [0, \infty]$ be measurable, and let $X$ and $Y$ be random
variables on a probability space $(\Omega, P)$ such that $(X, Y)$ has the law with density $f$
with respect to $\mu \otimes \nu$. Then $X$ and $Y$ are independent if and only if the conditional
density $f_{Y | X = x}$ (`condDensity ν f x`) does not depend on $x$: there is a function
$q : \beta \to [0, \infty]$ such that, for almost every $x$ with respect to the law of $X$,
$f_{Y | X = x} = q$ $\nu$-almost everywhere. -/
theorem indepFun_iff_exists_condDensity_ae_eq [SigmaFinite ν] (hf : Measurable f)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) ((μ.prod ν).withDensity f) P) :
    IndepFun X Y P ↔ ∃ q : β → ℝ≥0∞, ∀ᵐ x ∂P.map X, condDensity ν f x =ᵐ[ν] q := by
  have hcm : ∀ x, Measurable (condDensity ν f x) := fun x ↦
    (measurable_condDensity hf).comp measurable_prodMk_left
  rw [indepFun_iff_ae_withDensity_condDensity_eq hf hXY]
  constructor
  · intro h
    refine ⟨fun y ↦ ∫⁻ x', f (x', y) ∂μ, ?_⟩
    filter_upwards [h] with x hx
    exact (withDensity_eq_iff_of_sigmaFinite (hcm x).aemeasurable
      (hf.lintegral_prod_left').aemeasurable).1 hx
  · rintro ⟨q, hq⟩
    have hXm := hXY.aemeasurable.fst
    have hYm := hXY.aemeasurable.snd
    have hPY : P.map Y = ν.withDensity fun y ↦ ∫⁻ x', f (x', y) ∂μ := by
      rw [← Measure.snd_map_prodMk₀ hXm hYm, hXY.map_eq, Measure.snd_withDensity_prod hf]
    -- the conditional distribution is the fixed law `ν.withDensity q`, so `Y` has that law
    have hconst : condDistrib Y X P =ᵐ[P.map X] Kernel.const α (ν.withDensity q) := by
      filter_upwards [condDistrib_ae_eq_withDensity_condDensity hf hXY, hq] with x h1 h2
      rw [h1, Kernel.const_apply, withDensity_congr_ae h2]
    -- the common value is a probability, being the conditional distribution at some `x`
    obtain ⟨x, hx⟩ := hconst.exists
    have : IsProbabilityMeasure (ν.withDensity q) := by
      rw [← Kernel.const_apply (ν.withDensity q) x, ← hx]
      infer_instance
    have hjoint : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (ν.withDensity q) := by
      rw [(condDistrib_ae_eq_iff_measure_eq_compProd hXm hYm _).1 hconst,
        Measure.compProd_const]
    have hlaw : ν.withDensity q = ν.withDensity fun y ↦ ∫⁻ x', f (x', y) ∂μ := by
      rw [← hPY, ← Measure.snd_map_prodMk₀ hXm hYm, hjoint, Measure.snd_prod]
    filter_upwards [hq] with x hx
    rw [withDensity_congr_ae hx, hlaw]

end Pair

end ProbabilityTheory
