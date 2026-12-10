/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinContraction
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Geometric ergodicity of Wright–Fisher kernels

Cordero, Jorquera, Olivero and Videla model the fraction `x ∈ [0, 1]` of type-`0` individuals in a
population by a Markov chain on `[0, 1]`: at each step a
random fraction `δU` of the population, with `U` uniform on `[0, 1]`, is replaced by clonal
offspring of a type-`0` parent with probability `p`, and of a type-`1` parent otherwise. The new
fraction is `x + (1 - x) δU` in the first case and `x (1 - δU)` in the second, and the transition
kernel is the *Wright–Fisher kernel* `P_{δ,p}`,
`P_{δ,p} h(x) = p E[h(x + (1 - x) δU)] + (1 - p) E[h(x (1 - δU))]`.
In the *non-linear* chain the reproduction probability depends on the current state and its law:
if `Z_n` has law `ν_n`, then `Z_{n+1}` has law `P_{δ, s(Z_n, ν_n)}(Z_n, ·)`.

Here the state space is `unitInterval`, with its uniform probability measure `volume`, and
probability measures on it carry the Wasserstein-1 distance `W_1` of
`MathlibExt.MeasureTheory.OptimalTransport.Wasserstein`.

## Main definitions

* `updateZero δ x u`, `updateOne δ x u`: the new fractions `x + (1 - x) δu` and `x (1 - δu)`.
* `stateKernel δ q hq`: the kernel `x ↦ P_{δ, q(x)}(x, ·)` for a measurable `q`.
* `kernel δ p`: the Wright–Fisher kernel `P_{δ,p}`.
* `invariantLaw δ p`: an invariant probability measure `β_{δ,p}` of `P_{δ,p}`.
* `IsLipschitzInStateAndLaw L₁ L₂ s`: `|s(x, μ) - s(y, ν)| ≤ L₁ |x - y| + L₂ W_1(μ, ν)`.
* `nonlinearStep δ s ν`: the law `∫ P_{δ, s(x, ν)}(x, ·) dν(x)` of the next state of the
  non-linear chain from a state of law `ν`.

## Main results

* `geometric_ergodicity`: for `δ ∈ [0, 1]`,
  1. `P_{δ,p}` acts on bounded measurable functions by the formula above;
  2. for `δ > 0` and `p ∈ [0, 1]`, `β_{δ,p}` is the unique invariant probability measure of
     `P_{δ,p}`, and `W_1(μ P_{δ,p}ⁿ, β_{δ,p}) ≤ (1 - δ/2)ⁿ W_1(μ, β_{δ,p})` for every initial
     law `μ`;
  3. for `δ > 0` and `s` `(L₁, L₂)`-Lipschitz with `L₁ + L₂ < 1`, the non-linear chain has a
     unique invariant law `η`, the law of `Z_n` satisfies
     `W_1(Law(Z_n), η) ≤ (1 - δ (1 - L₁ - L₂)/2)ⁿ W_1(Law(Z_0), η)`, and if `s(x, μ)` does not
     depend on `x`, then `η = β_{δ,s̄}` for the unique `s̄ ∈ [0, 1]` with `s(0, β_{δ,s̄}) = s̄`.

## Implementation notes

The proofs follow the coupling of the source: both updates move two states `x, y` to points at
distance `(1 - δu) |x - y|`, so `x ↦ P_{δ,p} ψ(x)` is `(1 - δ/2)`-Lipschitz for every
`1`-Lipschitz `ψ`, and the two updates of one state lie at distance `δu`, so a change of the
reproduction probability by `ε` moves `P_{δ,p} ψ(x)` by at most `ε δ/2`. The Kantorovich–Rubinstein
formula turns these bounds into contractions of `W_1`, and
`exists_fixedPoint_of_wasserstein_contraction` gives the invariant laws and the geometric rates.

`IsLipschitzInStateAndLaw` uses the real value of `W_1`, which is finite on `[0, 1]`
(`wasserstein_lt_top_of_compactSpace`).
`nonlinearStep δ s ν` integrates `x ↦ P_{δ, s(x, ν)}(x, ·)`, which needs `x ↦ s(x, ν)` measurable;
an `(L₁, L₂)`-Lipschitz `s` is continuous in `x`. The constants of an `(L₁, L₂)`-Lipschitz map
are nonnegative (compare two states, then two Dirac masses), so item 3 needs no sign hypothesis.

## References

* F. Cordero, C. Jorquera, H. Olivero and L. Videla, "Wright–Fisher kernels: From linear to
  non-linear dynamics, ergodicity and McKean–Vlasov scaling limits", Electron. J. Probab. 31 (2026),
  1–49, doi 10.1214/26-ejp1511; numbering of arXiv:2410.13107v3 (the version read): Section 2.2 (the
  kernels), Theorem 2.1, Definition 2.6, equation (2.6), Theorem 2.7, Lemma 3.1 and Proposition 3.2.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace Domains.Biology.PopulationGenetics.WrightFisherKernel

/-- **Wright–Fisher update by a type-$0$ parent.** For $\delta, x, u \in [0, 1]$,
`updateZero δ x u` $= x + (1 - x)\,\delta u$, a point of $[0, 1]$.

Source: introduced here, for the new fraction $x + (1 - x)\,\delta U$ of type-$0$ individuals of
F. Cordero, C. Jorquera, H. Olivero and L. Videla, "Wright–Fisher kernels: From linear to non-linear
dynamics, ergodicity and McKean–Vlasov scaling limits", Electron. J. Probab. 31 (2026), 1–49,
doi 10.1214/26-ejp1511; numbering of arXiv:2410.13107v3 (the version read), Section 2.2, which is
defined there for a fraction $\delta U$ of the population replaced by offspring of a type-$0$
parent, with $\delta \in [0, 1]$ and $U$ uniform on $[0, 1]$. -/
def updateZero (δ x u : I) : I :=
  ⟨x + (1 - x) * δ * u, by
    have hx0 := unitInterval.nonneg x
    have hx1 := unitInterval.le_one x
    have hδ0 := unitInterval.nonneg δ
    have hδ1 := unitInterval.le_one δ
    have hu0 := unitInterval.nonneg u
    have hu1 := unitInterval.le_one u
    have hδu : (δ : ℝ) * u ≤ 1 := by nlinarith
    constructor
    · have : 0 ≤ (1 - (x : ℝ)) * δ * u := by
        have := sub_nonneg.mpr hx1
        positivity
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left hδu (sub_nonneg.mpr hx1)]⟩

/-- **Wright–Fisher update by a type-$1$ parent.** For $\delta, x, u \in [0, 1]$,
`updateOne δ x u` $= x(1 - \delta u)$, a point of $[0, 1]$.

Source: introduced here, for the new fraction $x(1 - \delta U)$ of type-$0$ individuals of F.
Cordero, C. Jorquera, H. Olivero and L. Videla, "Wright–Fisher kernels: From linear to non-linear
dynamics, ergodicity and McKean–Vlasov scaling limits", Electron. J. Probab. 31 (2026), 1–49,
doi 10.1214/26-ejp1511; numbering of arXiv:2410.13107v3 (the version read), Section 2.2, which is
defined there for a fraction $\delta U$ of the population replaced by offspring of a type-$1$
parent, with $\delta \in [0, 1]$ and $U$ uniform on $[0, 1]$. -/
def updateOne (δ x u : I) : I :=
  ⟨x * (1 - δ * u), by
    have hx0 := unitInterval.nonneg x
    have hx1 := unitInterval.le_one x
    have hδ0 := unitInterval.nonneg δ
    have hδ1 := unitInterval.le_one δ
    have hu0 := unitInterval.nonneg u
    have hu1 := unitInterval.le_one u
    have hδu : (δ : ℝ) * u ≤ 1 := by nlinarith
    have hδu0 : 0 ≤ (δ : ℝ) * u := mul_nonneg hδ0 hu0
    constructor
    · exact mul_nonneg hx0 (sub_nonneg.mpr hδu)
    · nlinarith⟩

/-- **Wright–Fisher kernel with a state-dependent reproduction probability.** For
$\delta \in [0, 1]$ and a measurable $q : [0, 1] \to [0, 1]$, `stateKernel δ q hq` is the Markov
kernel on $[0, 1]$ that maps $x$ to $q(x)$ times the law of `updateZero δ x U` plus $1 - q(x)$ times
the law of `updateOne δ x U`, for $U$ uniform on $[0, 1]$.

Source: introduced here, for the kernel $x \mapsto P_{\delta, p(x)}(x, \cdot)$ of the chain
$Z^{(\delta,p)}$ of F. Cordero, C. Jorquera, H. Olivero and L. Videla, "Wright–Fisher kernels: From
linear to non-linear dynamics, ergodicity and McKean–Vlasov scaling limits", Electron. J. Probab. 31
(2026), 1–49, doi 10.1214/26-ejp1511; numbering of arXiv:2410.13107v3 (the version read), Section
2.2.2, which is defined there for $\delta \in (0, 1]$ and $p : [0, 1] \to [0, 1]$. -/
def stateKernel (δ : I) (q : I → I) (hq : Measurable q) : Kernel I I where
  toFun x := ENNReal.ofReal (q x) • (volume : Measure I).map (updateZero δ x) +
    ENNReal.ofReal (1 - q x) • (volume : Measure I).map (updateOne δ x)
  measurable' := by
    have hcz : Continuous fun z : I × I => updateZero δ z.1 z.2 :=
      Continuous.subtype_mk (by fun_prop) _
    have hco : Continuous fun z : I × I => updateOne δ z.1 z.2 :=
      Continuous.subtype_mk (by fun_prop) _
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hz : ∀ x : I, (volume : Measure I).map (updateZero δ x) s =
        volume (Prod.mk x ⁻¹' ((fun z : I × I => updateZero δ z.1 z.2) ⁻¹' s)) := fun x =>
      Measure.map_apply (hcz.comp (continuous_const.prodMk continuous_id) :
        Continuous (updateZero δ x)).measurable hs
    have ho : ∀ x : I, (volume : Measure I).map (updateOne δ x) s =
        volume (Prod.mk x ⁻¹' ((fun z : I × I => updateOne δ z.1 z.2) ⁻¹' s)) := fun x =>
      Measure.map_apply (hco.comp (continuous_const.prodMk continuous_id) :
        Continuous (updateOne δ x)).measurable hs
    simp_rw [hz, ho]
    have hq1 : Measurable fun x => ENNReal.ofReal (q x) :=
      ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp hq)
    have hq2 : Measurable fun x => ENNReal.ofReal (1 - q x) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_subtype_coe.comp hq))
    exact (hq1.mul (measurable_measure_prodMk_left (hcz.measurable hs))).add
      (hq2.mul (measurable_measure_prodMk_left (hco.measurable hs)))

instance (δ : I) (q : I → I) (hq : Measurable q) : IsMarkovKernel (stateKernel δ q hq) := by
  refine ⟨fun x => ⟨?_⟩⟩
  change (ENNReal.ofReal (q x) • (volume : Measure I).map (updateZero δ x) +
    ENNReal.ofReal (1 - q x) • (volume : Measure I).map (updateOne δ x)) Set.univ = 1
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one,
    ← ENNReal.ofReal_add (unitInterval.nonneg (q x)) (sub_nonneg.mpr (unitInterval.le_one (q x))),
    add_sub_cancel, ENNReal.ofReal_one]

/-- **Wright–Fisher kernel.** For $\delta, p \in [0, 1]$, `kernel δ p` is the Markov kernel
$P_{\delta,p}$ on $[0, 1]$ that maps $x$ to $p$ times the law of `updateZero δ x U` plus $1 - p$
times the law of `updateOne δ x U`, for $U$ uniform on $[0, 1]$: the kernel `stateKernel` with the
constant reproduction probability $p$.

Source: introduced here, for the Wright–Fisher kernel $P_{\delta,p}$ of F. Cordero, C. Jorquera,
H. Olivero and L. Videla, "Wright–Fisher kernels: From linear to non-linear dynamics, ergodicity and
McKean–Vlasov scaling limits", Electron. J. Probab. 31 (2026), 1–49, doi 10.1214/26-ejp1511;
numbering of arXiv:2410.13107v3 (the version read), Section 2.2, which is defined there for
$\delta, p \in [0, 1]$ by
$P_{\delta,p} h(x) = p\,\mathbb E[h(x + (1 - x)\delta U)] + (1 - p)\,\mathbb E[h(x(1 - \delta U))]$
for bounded measurable $h$. -/
def kernel (δ p : I) : Kernel I I :=
  stateKernel δ (fun _ => p) measurable_const

instance (δ p : I) : IsMarkovKernel (kernel δ p) :=
  inferInstanceAs (IsMarkovKernel (stateKernel δ (fun _ => p) measurable_const))

/-- **Invariant law of a Wright–Fisher kernel.** For $\delta, p \in [0, 1]$, `invariantLaw δ p` is a
probability measure $\beta$ on $[0, 1]$ with $\beta P_{\delta,p} = \beta$, chosen among them (an
arbitrary probability measure if there were none).

Source: introduced here, for the invariant distribution $\beta_{\delta,p}$ of F. Cordero, C.
Jorquera, H. Olivero and L. Videla, "Wright–Fisher kernels: From linear to non-linear dynamics,
ergodicity and McKean–Vlasov scaling limits", Electron. J. Probab. 31 (2026), 1–49, doi
10.1214/26-ejp1511; numbering of arXiv:2410.13107v3 (the version read), Theorem 2.1, which is
defined there for $\delta \in (0, 1]$ and $p \in [0, 1]$ as the unique invariant distribution of
$P_{\delta,p}$. -/
def invariantLaw (δ p : I) : ProbabilityMeasure I :=
  @Classical.epsilon _ ⟨⟨Measure.dirac 0, inferInstance⟩⟩ fun μ =>
    (kernel δ p).Invariant (μ : Measure I)

/-- **(L₁, L₂)-Lipschitz reproduction probability.** For reals $L_1$ and $L_2$, a map $s$ from
$[0, 1] \times \mathcal P([0, 1])$ to $[0, 1]$ is $(L_1, L_2)$-Lipschitz when
$|s(x, \mu) - s(y, \nu)| \le L_1 |x - y| + L_2 W_1(\mu, \nu)$ for all $x, y \in [0, 1]$ and all
probability measures $\mu, \nu$ on $[0, 1]$, where $W_1(\mu, \nu)$ is the Wasserstein-1 distance,
read as a real number.

Source: introduced here, for the $(L_1, L_2)$-Lipschitz maps
$p : [0, 1] \times \mathcal P \to [0, 1]$ of F. Cordero, C. Jorquera, H. Olivero and L. Videla,
"Wright–Fisher kernels: From linear to non-linear dynamics, ergodicity and McKean–Vlasov scaling
limits", Electron. J. Probab. 31 (2026), 1–49, doi 10.1214/26-ejp1511; numbering of
arXiv:2410.13107v3 (the version read), Definition 2.6, which is stated there for $L_1, L_2 > 0$. -/
def IsLipschitzInStateAndLaw (L₁ L₂ : ℝ) (s : I → ProbabilityMeasure I → I) : Prop :=
  ∀ x y μ ν, |(s x μ : ℝ) - s y ν| ≤ L₁ * |(x : ℝ) - y| + L₂ * (wasserstein 1 μ ν).toReal

open scoped Classical in
/-- **Step of the non-linear Wright–Fisher chain.** For $\delta \in [0, 1]$, a map $s$ from
$[0, 1] \times \mathcal P([0, 1])$ to $[0, 1]$ and a probability measure $\nu$ on $[0, 1]$,
`nonlinearStep δ s ν` is the probability measure $\int P_{\delta, s(x, \nu)}(x, \cdot)\, d\nu(x)$,
read as $\nu$ when $x \mapsto s(x, \nu)$ is not measurable.

Source: introduced here, for the law of $Z_{n+1}$ given $\mathrm{Law}(Z_n) = \nu_n$ in the
non-linear Wright–Fisher Markov chain of F. Cordero, C. Jorquera, H. Olivero and L. Videla,
"Wright–Fisher kernels: From linear to non-linear dynamics, ergodicity and McKean–Vlasov scaling
limits", Electron. J. Probab. 31 (2026), 1–49, doi 10.1214/26-ejp1511; numbering of
arXiv:2410.13107v3 (the version read), Section 2.2.3, equation (2.6),
$Z_{n+1} \sim P_{\delta, p(Z_n, \nu_n)}(Z_n, \cdot)$, which is defined there for $\delta \in (0, 1)$
and a map $p : [0, 1] \times \mathcal P \to [0, 1]$. -/
def nonlinearStep (δ : I) (s : I → ProbabilityMeasure I → I) (ν : ProbabilityMeasure I) :
    ProbabilityMeasure I :=
  if h : Measurable fun x => s x ν then ν.bind (stateKernel δ (fun x => s x ν) h) else ν

/-! ### The updates -/

private theorem continuous_updateZero (δ : I) : Continuous fun z : I × I => updateZero δ z.1 z.2 :=
  Continuous.subtype_mk (by fun_prop) _

private theorem continuous_updateOne (δ : I) : Continuous fun z : I × I => updateOne δ z.1 z.2 :=
  Continuous.subtype_mk (by fun_prop) _

private theorem continuous_updateZero_right (δ x : I) : Continuous (updateZero δ x) :=
  (continuous_updateZero δ).comp (continuous_const.prodMk continuous_id)

private theorem continuous_updateOne_right (δ x : I) : Continuous (updateOne δ x) :=
  (continuous_updateOne δ).comp (continuous_const.prodMk continuous_id)

private theorem stateKernel_apply (δ : I) {q : I → I} (hq : Measurable q) (x : I) :
    stateKernel δ q hq x = ENNReal.ofReal (q x) • (volume : Measure I).map (updateZero δ x) +
      ENNReal.ofReal (1 - q x) • (volume : Measure I).map (updateOne δ x) :=
  rfl

private theorem dist_updateZero (δ x y u : I) :
    dist (updateZero δ x u) (updateZero δ y u) = (1 - δ * u) * dist x y := by
  have hδu : (δ : ℝ) * u ≤ 1 := by
    nlinarith [unitInterval.le_one δ, unitInterval.nonneg u, unitInterval.le_one u,
      unitInterval.nonneg δ]
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  change |(x : ℝ) + (1 - x) * δ * u - (y + (1 - y) * δ * u)| = _
  rw [show (x : ℝ) + (1 - x) * δ * u - (y + (1 - y) * δ * u) = (1 - δ * u) * (x - y) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hδu)]

private theorem dist_updateOne (δ x y u : I) :
    dist (updateOne δ x u) (updateOne δ y u) = (1 - δ * u) * dist x y := by
  have hδu : (δ : ℝ) * u ≤ 1 := by
    nlinarith [unitInterval.le_one δ, unitInterval.nonneg u, unitInterval.le_one u,
      unitInterval.nonneg δ]
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  change |(x : ℝ) * (1 - δ * u) - y * (1 - δ * u)| = _
  rw [show (x : ℝ) * (1 - δ * u) - y * (1 - δ * u) = (1 - δ * u) * (x - y) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hδu)]

private theorem dist_updateZero_updateOne (δ x u : I) :
    dist (updateZero δ x u) (updateOne δ x u) = δ * u := by
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(x : ℝ) + (1 - x) * δ * u - x * (1 - δ * u)| = _
  rw [show (x : ℝ) + (1 - x) * δ * u - x * (1 - δ * u) = δ * u by ring,
    abs_of_nonneg (mul_nonneg (unitInterval.nonneg δ) (unitInterval.nonneg u))]

/-! ### Integrals over the unit interval -/

/-- A continuous function on `[0, 1]` is integrable for every finite measure. -/
private theorem integrable_of_continuous {f : I → ℝ} (hf : Continuous f) (μ : Measure I)
    [IsFiniteMeasure μ] : Integrable f μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable μ

private theorem integral_coe : ∫ u : I, (u : ℝ) = 1 / 2 := by
  have h := unitInterval.measurePreserving_coe.integral_comp
    (MeasurableEmbedding.subtype_coe measurableSet_Icc) (fun x : ℝ => x)
  rw [h]
  change ∫ x in Set.Icc (0 : ℝ) 1, x = 1 / 2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- `∫_{[0,1]} (a + b u) du = a + b / 2`. -/
private theorem integral_affine (a b : ℝ) : ∫ u : I, (a + b * u) = a + b / 2 := by
  rw [integral_add (integrable_const a) (integrable_of_continuous (by fun_prop) _),
    integral_const, integral_const_mul, integral_coe]
  simp
  ring

/-! ### The action of the kernels -/

/-- The action of the kernel with reproduction probability `q` on a bounded measurable function. -/
private theorem integral_stateKernel (δ : I) {q : I → I} (hq : Measurable q) (x : I)
    {h : I → ℝ} (hh : Measurable h) (hb : ∃ C, ∀ y, |h y| ≤ C) :
    ∫ y, h y ∂(stateKernel δ q hq x) =
      (q x : ℝ) * (∫ u, h (updateZero δ x u)) + (1 - q x) * (∫ u, h (updateOne δ x u)) := by
  obtain ⟨C, hC⟩ := hb
  have hint : ∀ (μ : Measure I) [IsFiniteMeasure μ], Integrable h μ := fun μ _ =>
    Integrable.of_bound hh.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC y)
  rw [stateKernel_apply, integral_add_measure ((hint _).smul_measure ENNReal.ofReal_ne_top)
      ((hint _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_map (continuous_updateZero_right δ x).measurable.aemeasurable hh.aestronglyMeasurable,
    integral_map (continuous_updateOne_right δ x).measurable.aemeasurable hh.aestronglyMeasurable,
    ENNReal.toReal_ofReal (unitInterval.nonneg (q x)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (unitInterval.le_one (q x))), smul_eq_mul, smul_eq_mul]

/-- For a `1`-Lipschitz `ψ`, the average of `ψ` over an update, as a function of the state, moves
by at most `(1 - δ/2) |x - y|`. -/
private theorem abs_integral_sub_le {ψ : I → ℝ} (hψ : LipschitzWith 1 ψ) (δ x y : I)
    {g : I → I → I} (hg : Continuous fun z : I × I => g z.1 z.2)
    (hdist : ∀ x y u, dist (g x u) (g y u) = (1 - δ * u) * dist x y) :
    |(∫ u, ψ (g x u)) - (∫ u, ψ (g y u))| ≤ (1 - δ / 2) * dist x y := by
  have hcx : Continuous fun u => ψ (g x u) :=
    hψ.continuous.comp (hg.comp (continuous_const.prodMk continuous_id))
  have hcy : Continuous fun u => ψ (g y u) :=
    hψ.continuous.comp (hg.comp (continuous_const.prodMk continuous_id))
  rw [← integral_sub (integrable_of_continuous hcx _) (integrable_of_continuous hcy _)]
  calc |∫ u, (ψ (g x u) - ψ (g y u))| = ‖∫ u, (ψ (g x u) - ψ (g y u))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ u : I, (dist x y + (-((δ : ℝ) * dist x y)) * (u : ℝ)) := by
        refine norm_integral_le_of_norm_le
          (g := fun u : I => dist x y + (-((δ : ℝ) * dist x y)) * (u : ℝ))
          (integrable_of_continuous (by fun_prop) volume) (Filter.Eventually.of_forall fun u => ?_)
        have h := hψ.dist_le_mul (g x u) (g y u)
        rw [hdist, NNReal.coe_one, one_mul, Real.dist_eq] at h
        rw [Real.norm_eq_abs]
        linarith
    _ = (1 - δ / 2) * dist x y := by rw [integral_affine]; ring

/-- For a `1`-Lipschitz `ψ`, the averages of `ψ` over the two updates of a state differ by at most
`δ/2`. -/
private theorem abs_integral_updateZero_sub_updateOne_le {ψ : I → ℝ} (hψ : LipschitzWith 1 ψ)
    (δ x : I) : |(∫ u, ψ (updateZero δ x u)) - (∫ u, ψ (updateOne δ x u))| ≤ δ / 2 := by
  have hcz : Continuous fun u => ψ (updateZero δ x u) :=
    hψ.continuous.comp (continuous_updateZero_right δ x)
  have hco : Continuous fun u => ψ (updateOne δ x u) :=
    hψ.continuous.comp (continuous_updateOne_right δ x)
  rw [← integral_sub (integrable_of_continuous hcz _) (integrable_of_continuous hco _)]
  calc |∫ u, (ψ (updateZero δ x u) - ψ (updateOne δ x u))| =
        ‖∫ u, (ψ (updateZero δ x u) - ψ (updateOne δ x u))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u : I, ((0 : ℝ) + (δ : ℝ) * (u : ℝ)) := by
        refine norm_integral_le_of_norm_le (g := fun u : I => (0 : ℝ) + (δ : ℝ) * (u : ℝ))
          (integrable_of_continuous (by fun_prop) volume) (Filter.Eventually.of_forall fun u => ?_)
        have h := hψ.dist_le_mul (updateZero δ x u) (updateOne δ x u)
        rw [dist_updateZero_updateOne, NNReal.coe_one, one_mul, Real.dist_eq] at h
        rw [Real.norm_eq_abs]
        linarith
    _ = δ / 2 := by rw [integral_affine]; ring

/-- A `1`-Lipschitz function on `[0, 1]` is bounded. -/
private theorem exists_abs_le_of_lipschitz {ψ : I → ℝ} (hψ : LipschitzWith 1 ψ) :
    ∃ C, ∀ y, |ψ y| ≤ C := by
  refine ⟨|ψ 0| + 1, fun y => ?_⟩
  have h := hψ.dist_le_mul y 0
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
  have hy : dist y 0 ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hy0 := unitInterval.nonneg y
    have hy1 := unitInterval.le_one y
    simp only [Set.Icc.coe_zero, sub_zero]
    rw [abs_of_nonneg hy0]
    exact hy1
  have := abs_sub_abs_le_abs_sub (ψ y) (ψ 0)
  linarith

/-- The average of a `1`-Lipschitz function over `stateKernel δ q hq x`. -/
private theorem integral_stateKernel_of_lipschitz {ψ : I → ℝ} (hψ : LipschitzWith 1 ψ) (δ : I)
    {q : I → I} (hq : Measurable q) (x : I) :
    ∫ y, ψ y ∂(stateKernel δ q hq x) =
      (q x : ℝ) * (∫ u, ψ (updateZero δ x u)) + (1 - q x) * (∫ u, ψ (updateOne δ x u)) :=
  integral_stateKernel δ hq x hψ.continuous.measurable (exists_abs_le_of_lipschitz hψ)

/-- The average of a `1`-Lipschitz function over `P_{δ,p}(x, ·)`. -/
private theorem integral_kernel_of_lipschitz {ψ : I → ℝ} (hψ : LipschitzWith 1 ψ) (δ p x : I) :
    ∫ y, ψ y ∂(kernel δ p x) =
      (p : ℝ) * (∫ u, ψ (updateZero δ x u)) + (1 - p) * (∫ u, ψ (updateOne δ x u)) :=
  integral_stateKernel_of_lipschitz hψ δ measurable_const x

/-! ### The linear chain -/

/-- `x ↦ P_{δ,p} ψ(x)` is `(1 - δ/2)`-Lipschitz for a `1`-Lipschitz `ψ`. -/
private theorem lipschitz_integral_kernel (δ p : I) {ψ : I → ℝ} (hψ : LipschitzWith 1 ψ) :
    LipschitzWith (Real.toNNReal (1 - δ / 2)) fun x => ∫ y, ψ y ∂(kernel δ p x) := by
  have hK : (0 : ℝ) ≤ 1 - δ / 2 := by linarith [unitInterval.le_one δ]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, integral_kernel_of_lipschitz hψ, integral_kernel_of_lipschitz hψ,
    Real.coe_toNNReal _ hK]
  have hz := abs_integral_sub_le hψ δ x y (continuous_updateZero δ) (dist_updateZero δ)
  have ho := abs_integral_sub_le hψ δ x y (continuous_updateOne δ) (dist_updateOne δ)
  have hp0 := unitInterval.nonneg p
  have hp1 := sub_nonneg.mpr (unitInterval.le_one p)
  set a := (∫ u, ψ (updateZero δ x u)) - (∫ u, ψ (updateZero δ y u)) with ha
  set b := (∫ u, ψ (updateOne δ x u)) - (∫ u, ψ (updateOne δ y u)) with hb
  rw [show (p : ℝ) * (∫ u, ψ (updateZero δ x u)) + (1 - p) * (∫ u, ψ (updateOne δ x u)) -
      ((p : ℝ) * (∫ u, ψ (updateZero δ y u)) + (1 - p) * (∫ u, ψ (updateOne δ y u))) =
      (p : ℝ) * a + (1 - p) * b by rw [ha, hb]; ring]
  calc |(p : ℝ) * a + (1 - p) * b| ≤ (p : ℝ) * |a| + (1 - p) * |b| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hp1]
    _ ≤ (p : ℝ) * ((1 - δ / 2) * dist x y) + (1 - p) * ((1 - δ / 2) * dist x y) := by
        gcongr
    _ = (1 - δ / 2) * dist x y := by ring

/-- `P_{δ,p}` contracts `W_1` by the factor `1 - δ/2`. -/
private theorem wasserstein_bind_kernel_le (δ p : I) (μ ν : ProbabilityMeasure I) :
    wasserstein 1 (μ.bind (kernel δ p)) (ν.bind (kernel δ p)) ≤
      (Real.toNNReal (1 - δ / 2) : ℝ≥0∞) * wasserstein 1 μ ν :=
  wasserstein_one_bind_le (fun _ hψ => lipschitz_integral_kernel δ p hψ) μ ν

private theorem invariant_iff (δ p : I) (μ : ProbabilityMeasure I) :
    (kernel δ p).Invariant (μ : Measure I) ↔ μ.bind (kernel δ p) = μ := by
  constructor
  · intro h
    exact ProbabilityMeasure.toMeasure_injective h
  · intro h
    exact congrArg ProbabilityMeasure.toMeasure h

/-- Item 2 of the theorem: the invariant law of `P_{δ,p}` and the geometric rate. -/
private theorem linear_ergodicity {δ : I} (hδ : 0 < δ) (p : I) :
    (kernel δ p).Invariant (invariantLaw δ p : Measure I) ∧
      (∀ μ : ProbabilityMeasure I, (kernel δ p).Invariant (μ : Measure I) →
        μ = invariantLaw δ p) ∧
      ∀ (μ : ProbabilityMeasure I) (n : ℕ),
        wasserstein 1 ((fun ν => ν.bind (kernel δ p))^[n] μ) (invariantLaw δ p) ≤
          ENNReal.ofReal ((1 - δ / 2) ^ n) * wasserstein 1 μ (invariantLaw δ p) := by
  have hδ' : (0 : ℝ) < δ := hδ
  have hK : (0 : ℝ) ≤ 1 - δ / 2 := by linarith [unitInterval.le_one δ]
  have hc : Real.toNNReal (1 - δ / 2) < 1 := Real.toNNReal_lt_one.mpr (by linarith)
  obtain ⟨μ₀, hfix, huniq, hrate⟩ := exists_fixedPoint_of_wasserstein_contraction le_rfl hc
    (T := fun ν => ν.bind (kernel δ p)) (wasserstein_bind_kernel_le δ p)
  have hβ : (kernel δ p).Invariant (invariantLaw δ p : Measure I) :=
    Classical.epsilon_spec (p := fun μ : ProbabilityMeasure I =>
      (kernel δ p).Invariant (μ : Measure I)) ⟨μ₀, (invariant_iff δ p μ₀).mpr hfix⟩
  have hβeq : invariantLaw δ p = μ₀ := huniq _ ((invariant_iff δ p _).mp hβ)
  refine ⟨hβ, fun μ hμ => (huniq μ ((invariant_iff δ p μ).mp hμ)).trans hβeq.symm,
    fun μ n => ?_⟩
  rw [hβeq, ENNReal.ofReal_pow hK]
  exact hrate μ n

/-! ### The non-linear chain -/

/-- An `(L₁, L₂)`-Lipschitz map is Lipschitz in the state. -/
private theorem lipschitzWith_of_isLipschitz {L₁ L₂ : ℝ} {s : I → ProbabilityMeasure I → I}
    (hs : IsLipschitzInStateAndLaw L₁ L₂ s) (ν : ProbabilityMeasure I) :
    LipschitzWith (Real.toNNReal L₁) fun x => (s x ν : ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := hs x y ν ν
  rw [wasserstein_self one_pos, ENNReal.toReal_zero, mul_zero, add_zero] at h
  rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
  exact h.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L₁) (abs_nonneg _))

/-- The constants of an `(L₁, L₂)`-Lipschitz map are nonnegative. -/
private theorem nonneg_of_isLipschitz {L₁ L₂ : ℝ} {s : I → ProbabilityMeasure I → I}
    (hs : IsLipschitzInStateAndLaw L₁ L₂ s) : 0 ≤ L₁ ∧ 0 ≤ L₂ := by
  let d₀ : ProbabilityMeasure I := ⟨Measure.dirac 0, inferInstance⟩
  let d₁ : ProbabilityMeasure I := ⟨Measure.dirac 1, inferInstance⟩
  constructor
  · have h := hs 0 1 d₀ d₀
    rw [wasserstein_self one_pos, ENNReal.toReal_zero, mul_zero, add_zero] at h
    have h01 : |((0 : I) : ℝ) - ((1 : I) : ℝ)| = 1 := by simp
    rw [h01, mul_one] at h
    exact (abs_nonneg _).trans h
  · have h := hs 0 0 d₀ d₁
    have hW : (wasserstein 1 d₀ d₁).toReal = 1 := by
      rw [wasserstein_dirac one_pos, edist_dist, Subtype.dist_eq, Real.dist_eq]
      simp
    rw [sub_self, abs_zero, mul_zero, zero_add, hW, mul_one] at h
    exact (abs_nonneg _).trans h

/-- An `(L₁, L₂)`-Lipschitz map is measurable in the state. -/
private theorem measurable_of_isLipschitz {L₁ L₂ : ℝ} {s : I → ProbabilityMeasure I → I}
    (hs : IsLipschitzInStateAndLaw L₁ L₂ s) (ν : ProbabilityMeasure I) :
    Measurable fun x => s x ν :=
  (continuous_induced_rng.mpr (lipschitzWith_of_isLipschitz hs ν).continuous).measurable

private theorem toMeasure_nonlinearStep (δ : I) {s : I → ProbabilityMeasure I → I}
    {ν : ProbabilityMeasure I} (h : Measurable fun x => s x ν) :
    (nonlinearStep δ s ν : Measure I) =
      (ν : Measure I).bind (stateKernel δ (fun x => s x ν) h) := by
  rw [nonlinearStep, dite_eq_left h, ProbabilityMeasure.toMeasure_bind]

/-- The average of a `1`-Lipschitz function over a step of the non-linear chain. -/
private theorem integral_nonlinearStep (δ : I) {s : I → ProbabilityMeasure I → I}
    {ν : ProbabilityMeasure I} (h : Measurable fun x => s x ν) {ψ : I → ℝ}
    (hψ : LipschitzWith 1 ψ) :
    ∫ y, ψ y ∂(nonlinearStep δ s ν : Measure I) =
      ∫ x, ((s x ν : ℝ) * (∫ u, ψ (updateZero δ x u)) +
        (1 - s x ν) * (∫ u, ψ (updateOne δ x u))) ∂(ν : Measure I) := by
  rw [toMeasure_nonlinearStep δ h,
    Measure.integral_bind _ _ (integrable_of_continuous hψ.continuous _)]
  simp only [integral_stateKernel_of_lipschitz hψ]

/-- The step of the non-linear chain contracts `W_1` by the factor `1 - δ (1 - L₁ - L₂)/2`. -/
private theorem wasserstein_nonlinearStep_le (δ : I) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    {s : I → ProbabilityMeasure I → I} (hs : IsLipschitzInStateAndLaw L₁ L₂ s)
    (ν ν' : ProbabilityMeasure I) :
    wasserstein 1 (nonlinearStep δ s ν) (nonlinearStep δ s ν') ≤
      ENNReal.ofReal (1 - δ * (1 - L₁ - L₂) / 2) * wasserstein 1 ν ν' := by
  have hδ0 := unitInterval.nonneg δ
  have hδ1 := unitInterval.le_one δ
  have hfin : wasserstein 1 ν ν' ≠ ⊤ := (wasserstein_lt_top_of_compactSpace le_rfl ν ν').ne
  set W := (wasserstein 1 ν ν').toReal with hW_def
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hcnn : 0 ≤ 1 - (δ : ℝ) * (1 - L₁ - L₂) / 2 := by nlinarith
  calc wasserstein 1 (nonlinearStep δ s ν) (nonlinearStep δ s ν')
      ≤ ENNReal.ofReal ((1 - δ * (1 - L₁ - L₂) / 2) * W) := by
        refine wasserstein_one_le_of_forall_lipschitz fun ψ hψ => ?_
        rw [integral_nonlinearStep δ (measurable_of_isLipschitz hs ν) hψ,
          integral_nonlinearStep δ (measurable_of_isLipschitz hs ν') hψ]
        set A : I → ℝ := fun x => ∫ u, ψ (updateZero δ x u) with hA
        set B : I → ℝ := fun x => ∫ u, ψ (updateOne δ x u) with hB
        set F : ProbabilityMeasure I → I → ℝ :=
          fun ρ x => (s x ρ : ℝ) * A x + (1 - s x ρ) * B x with hF
        change ∫ x, F ν x ∂(ν : Measure I) - ∫ x, F ν' x ∂(ν' : Measure I) ≤ _
        have hAB : ∀ x, |A x - B x| ≤ δ / 2 := fun x =>
          abs_integral_updateZero_sub_updateOne_le hψ δ x
        have hAA : ∀ x y, |A x - A y| ≤ (1 - δ / 2) * dist x y := fun x y =>
          abs_integral_sub_le hψ δ x y (continuous_updateZero δ) (dist_updateZero δ)
        have hBB : ∀ x y, |B x - B y| ≤ (1 - δ / 2) * dist x y := fun x y =>
          abs_integral_sub_le hψ δ x y (continuous_updateOne δ) (dist_updateOne δ)
        have hK1 : (0 : ℝ) ≤ 1 - δ / 2 := by linarith
        have hAc : Continuous A := by
          refine LipschitzWith.continuous (K := Real.toNNReal (1 - δ / 2)) ?_
          refine LipschitzWith.of_dist_le_mul fun x y => ?_
          rw [Real.dist_eq, Real.coe_toNNReal _ hK1]
          exact hAA x y
        have hBc : Continuous B := by
          refine LipschitzWith.continuous (K := Real.toNNReal (1 - δ / 2)) ?_
          refine LipschitzWith.of_dist_le_mul fun x y => ?_
          rw [Real.dist_eq, Real.coe_toNNReal _ hK1]
          exact hBB x y
        have hFcont : ∀ ρ, Continuous (F ρ) := by
          intro ρ
          have hρ : Continuous fun x => (s x ρ : ℝ) :=
            (lipschitzWith_of_isLipschitz hs ρ).continuous
          exact (hρ.mul hAc).add ((continuous_const.sub hρ).mul hBc)
        have hint : ∀ ρ (μ : ProbabilityMeasure I), Integrable (F ρ) (μ : Measure I) :=
          fun ρ μ => integrable_of_continuous (hFcont ρ) _
        -- `F ν` is Lipschitz in the state
        have hK : (0 : ℝ) ≤ 1 - δ / 2 + L₁ * δ / 2 := by nlinarith
        have hFlip : LipschitzWith (Real.toNNReal (1 - δ / 2 + L₁ * δ / 2)) (F ν) := by
          refine LipschitzWith.of_dist_le_mul fun x y => ?_
          have hsxy := hs x y ν ν
          rw [wasserstein_self one_pos, ENNReal.toReal_zero, mul_zero, add_zero] at hsxy
          have hsx0 := unitInterval.nonneg (s x ν)
          have hsx1 := sub_nonneg.mpr (unitInterval.le_one (s x ν))
          have hdxy : |(x : ℝ) - y| = dist x y := by rw [Subtype.dist_eq, Real.dist_eq]
          rw [hdxy] at hsxy
          rw [Real.dist_eq, Real.coe_toNNReal _ hK]
          change |(s x ν : ℝ) * A x + (1 - s x ν) * B x - ((s y ν : ℝ) * A y + (1 - s y ν) * B y)|
            ≤ _
          rw [show (s x ν : ℝ) * A x + (1 - s x ν) * B x - ((s y ν : ℝ) * A y + (1 - s y ν) * B y)
              = (s x ν : ℝ) * (A x - A y) + (1 - s x ν) * (B x - B y) +
                ((s x ν : ℝ) - s y ν) * (A y - B y) by ring]
          have h1 : |(s x ν : ℝ) * (A x - A y)| ≤ (s x ν : ℝ) * ((1 - δ / 2) * dist x y) := by
            rw [abs_mul, abs_of_nonneg hsx0]
            exact mul_le_mul_of_nonneg_left (hAA x y) hsx0
          have h2 : |(1 - (s x ν : ℝ)) * (B x - B y)| ≤
              (1 - (s x ν : ℝ)) * ((1 - δ / 2) * dist x y) := by
            rw [abs_mul, abs_of_nonneg hsx1]
            exact mul_le_mul_of_nonneg_left (hBB x y) hsx1
          have h3 : |((s x ν : ℝ) - s y ν) * (A y - B y)| ≤ (L₁ * dist x y) * (δ / 2) := by
            rw [abs_mul]
            exact mul_le_mul hsxy (hAB y) (abs_nonneg _) (mul_nonneg hL₁ dist_nonneg)
          have h4 := abs_add_le ((s x ν : ℝ) * (A x - A y)) ((1 - s x ν) * (B x - B y))
          have h5 := abs_add_le ((s x ν : ℝ) * (A x - A y) + (1 - s x ν) * (B x - B y))
            (((s x ν : ℝ) - s y ν) * (A y - B y))
          nlinarith
        -- `F ν` and `F ν'` differ by at most `L₂ W δ/2`
        have hFF : ∀ x, |F ν x - F ν' x| ≤ L₂ * W * (δ / 2) := by
          intro x
          have hsνν := hs x x ν ν'
          rw [sub_self, abs_zero, mul_zero, zero_add] at hsνν
          change |(s x ν : ℝ) * A x + (1 - s x ν) * B x - ((s x ν' : ℝ) * A x +
              (1 - s x ν') * B x)| ≤ _
          rw [show (s x ν : ℝ) * A x + (1 - s x ν) * B x - ((s x ν' : ℝ) * A x +
              (1 - s x ν') * B x) = ((s x ν : ℝ) - s x ν') * (A x - B x) by ring, abs_mul]
          exact mul_le_mul hsνν (hAB x) (abs_nonneg _) (mul_nonneg hL₂ hW0)
        -- the first part, by the Kantorovich–Rubinstein bound for `F ν`
        have hpart1 : ∫ x, F ν x ∂(ν : Measure I) - ∫ x, F ν x ∂(ν' : Measure I) ≤
            (1 - δ / 2 + L₁ * δ / 2) * W := by
          have h := enorm_integral_sub_le_mul_wasserstein_one hFlip (hint ν ν) (hint ν ν')
          have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) h
          rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ hK] at h'
          exact (le_abs_self _).trans h'
        -- the second part, by the bound on `F ν - F ν'`
        have hpart2 : ∫ x, F ν x ∂(ν' : Measure I) - ∫ x, F ν' x ∂(ν' : Measure I) ≤
            L₂ * W * (δ / 2) := by
          rw [← integral_sub (hint ν ν') (hint ν' ν')]
          calc ∫ x, (F ν x - F ν' x) ∂(ν' : Measure I)
              ≤ ∫ _, L₂ * W * (δ / 2) ∂(ν' : Measure I) :=
                integral_mono ((hint ν ν').sub (hint ν' ν')) (integrable_const _)
                  fun x => (le_abs_self _).trans (hFF x)
            _ = L₂ * W * (δ / 2) := by simp
        nlinarith
    _ = ENNReal.ofReal (1 - δ * (1 - L₁ - L₂) / 2) * wasserstein 1 ν ν' := by
        rw [ENNReal.ofReal_mul hcnn, hW_def, ENNReal.ofReal_toReal hfin]

/-! ### The theorem -/

/-- **Geometric ergodicity of Wright–Fisher kernels.** Let `δ ∈ [0, 1]`, write `W_1` for the
Wasserstein-1 distance between probability measures on `[0, 1]`, and `μ P_{δ,p}ⁿ` for the law
after `n` steps of the Wright–Fisher kernel `P_{δ,p}` from an initial law `μ`.
1. For `p, x ∈ [0, 1]` and every bounded measurable `h : [0, 1] → ℝ`,
   `∫ h dP_{δ,p}(x, ·) = p ∫ h(x + (1 - x) δu) du + (1 - p) ∫ h(x (1 - δu)) du`, the integrals
   in `u` with respect to the uniform probability measure on `[0, 1]`.
2. If `δ > 0`, then for every `p ∈ [0, 1]` the law `β_{δ,p} = invariantLaw δ p` is invariant for
   `P_{δ,p}`, every invariant probability measure of `P_{δ,p}` equals `β_{δ,p}`, and
   `W_1(μ P_{δ,p}ⁿ, β_{δ,p}) ≤ (1 - δ/2)ⁿ W_1(μ, β_{δ,p})` for every probability measure `μ` on
   `[0, 1]` and every `n`.
3. If `δ > 0` and `s` is `(L₁, L₂)`-Lipschitz with `L₁ + L₂ < 1`, then there is a probability
   measure `η` on `[0, 1]` with `nonlinearStep δ s η = η`, every probability measure `ν` with
   `nonlinearStep δ s ν = ν` equals `η`, and `W_1(νₙ, η) ≤ (1 - δ (1 - L₁ - L₂)/2)ⁿ W_1(ν, η)`
   for every `ν` and `n`, where `νₙ`, the `n`-th iterate of `nonlinearStep δ s` from `ν`, is the
   law after `n` steps of the non-linear chain from the law `ν`. If moreover `s(x, μ)` does not
   depend on `x`, then with `s̄ = s(0, η)`, `η = β_{δ,s̄}`, `s(0, β_{δ,s̄}) = s̄`, and every
   `t ∈ [0, 1]` with `s(0, β_{δ,t}) = t` equals `s̄`.

Source: F. Cordero, C. Jorquera, H. Olivero and L. Videla, "Wright–Fisher kernels: From linear to
non-linear dynamics, ergodicity and McKean–Vlasov scaling limits", Electron. J. Probab. 31 (2026),
1–49, doi 10.1214/26-ejp1511; numbering of arXiv:2410.13107v3 (the version read): item 1 is the
definition of `P_{δ,p}` there (Section 2.2), for `δ, p ∈ [0, 1]`; item 2 is Theorem 2.1, stated
there for `δ ∈ (0, 1]` and `p ∈ [0, 1]`; item 3 is Theorem 2.7, stated there for `δ ∈ (0, 1)` and
`(L₁, L₂)`-Lipschitz maps with `L₁, L₂ > 0` and `L₁ + L₂ < 1`, with `η = β_{δ,s̄}` for the unique
solution `s̄` of `s(0, β_{δ,s}) = s` when `s(x, μ)` does not depend on `x`. Derived here for `δ = 1`
in item 3, and for `L₁ = 0` or `L₂ = 0`. -/
theorem geometric_ergodicity (δ : I) :
    (∀ (p x : I) {h : I → ℝ}, Measurable h → (∃ C, ∀ y, |h y| ≤ C) →
      ∫ y, h y ∂(kernel δ p x) =
        (p : ℝ) * (∫ u, h (updateZero δ x u)) + (1 - p) * (∫ u, h (updateOne δ x u))) ∧
    (0 < δ → ∀ p : I,
      (kernel δ p).Invariant (invariantLaw δ p : Measure I) ∧
      (∀ μ : ProbabilityMeasure I, (kernel δ p).Invariant (μ : Measure I) →
        μ = invariantLaw δ p) ∧
      ∀ (μ : ProbabilityMeasure I) (n : ℕ),
        wasserstein 1 ((fun ν => ν.bind (kernel δ p))^[n] μ) (invariantLaw δ p) ≤
          ENNReal.ofReal ((1 - δ / 2) ^ n) * wasserstein 1 μ (invariantLaw δ p)) ∧
    (0 < δ → ∀ {L₁ L₂ : ℝ} {s : I → ProbabilityMeasure I → I}, L₁ + L₂ < 1 →
      IsLipschitzInStateAndLaw L₁ L₂ s →
      ∃ η : ProbabilityMeasure I, nonlinearStep δ s η = η ∧
        (∀ ν, nonlinearStep δ s ν = ν → ν = η) ∧
        (∀ (ν : ProbabilityMeasure I) (n : ℕ),
          wasserstein 1 ((nonlinearStep δ s)^[n] ν) η ≤
            ENNReal.ofReal ((1 - δ * (1 - L₁ - L₂) / 2) ^ n) * wasserstein 1 ν η) ∧
        ((∀ x y μ, s x μ = s y μ) →
          η = invariantLaw δ (s 0 η) ∧ s 0 (invariantLaw δ (s 0 η)) = s 0 η ∧
            ∀ t : I, s 0 (invariantLaw δ t) = t → t = s 0 η)) := by
  refine ⟨fun p x h hh hb => integral_stateKernel δ measurable_const x hh hb,
    fun hδ p => linear_ergodicity hδ p,
    fun hδ L₁ L₂ s hL hs => ?_⟩
  obtain ⟨hL₁, hL₂⟩ := nonneg_of_isLipschitz hs
  have hδ' : (0 : ℝ) < δ := hδ
  have hδ1 := unitInterval.le_one δ
  have hcnn : (0 : ℝ) ≤ 1 - δ * (1 - L₁ - L₂) / 2 := by nlinarith
  have hc : Real.toNNReal (1 - δ * (1 - L₁ - L₂) / 2) < 1 :=
    Real.toNNReal_lt_one.mpr (by nlinarith)
  have hT : ∀ ν ν', wasserstein 1 (nonlinearStep δ s ν) (nonlinearStep δ s ν') ≤
      (Real.toNNReal (1 - δ * (1 - L₁ - L₂) / 2) : ℝ≥0∞) * wasserstein 1 ν ν' :=
    fun ν ν' => wasserstein_nonlinearStep_le δ hL₁ hL₂ hs ν ν'
  obtain ⟨η, hfix, huniq, hrate⟩ := exists_fixedPoint_of_wasserstein_contraction le_rfl hc hT
  refine ⟨η, hfix, huniq, fun ν n => ?_, fun hconst => ?_⟩
  · rw [ENNReal.ofReal_pow hcnn]
    exact hrate ν n
  · -- when `s` does not depend on the state, a step is a step of the linear kernel
    have hstep : ∀ ν : ProbabilityMeasure I, nonlinearStep δ s ν = ν.bind (kernel δ (s 0 ν)) := by
      intro ν
      have hm : Measurable fun x => s x ν := by
        simp_rw [hconst _ 0 ν]
        exact measurable_const
      apply ProbabilityMeasure.toMeasure_injective
      rw [toMeasure_nonlinearStep δ hm, ProbabilityMeasure.toMeasure_bind]
      congr 1
      ext x : 1
      change stateKernel δ (fun x => s x ν) hm x = stateKernel δ (fun _ => s 0 ν) measurable_const x
      rw [stateKernel_apply, stateKernel_apply, hconst x 0 ν]
    have hηinv : (kernel δ (s 0 η)).Invariant (η : Measure I) := by
      rw [invariant_iff, ← hstep]
      exact hfix
    have hηβ : η = invariantLaw δ (s 0 η) := (linear_ergodicity hδ (s 0 η)).2.1 η hηinv
    refine ⟨hηβ, by rw [← hηβ], fun t ht => ?_⟩
    have hβ := (linear_ergodicity hδ t).1
    have hβfix : nonlinearStep δ s (invariantLaw δ t) = invariantLaw δ t := by
      rw [hstep, ht]
      exact (invariant_iff δ t _).mp hβ
    have hβη : invariantLaw δ t = η := huniq _ hβfix
    rw [← ht, hβη]

end Domains.Biology.PopulationGenetics.WrightFisherKernel
