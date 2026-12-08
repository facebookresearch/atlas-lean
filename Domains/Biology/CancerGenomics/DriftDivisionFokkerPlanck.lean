/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionThreshold
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fokker–Planck equation of the drift–division tumour model

Each tumour cell carries a trait `x ≥ 0`, its remaining time to division. The trait drifts to
the origin at unit speed. At `0` the cell divides into two cells whose traits `(y, z)` are drawn
from a symmetric probability density `G` on `[0, ∞)²`, and therapy kills each cell at constant
rate `m`. A population is a finite configuration `γ ⊂ [0, ∞)`, and the density `f_t` of its law
with respect to the Lebesgue–Poisson measure `λ` solves the Fokker–Planck equation
`d f_t / dt = L f_t`,

  `(L f)(γ) = (D f)(γ) + m ∫_0^∞ f(γ ∪ x) dx - m |γ| f(γ)`
  `  + 2 ∑_{{x, y} ⊂ γ} G(x, y) f(γ \ {x, y} ∪ 0)`,

where `(D f)(γ) = d/dt f(γ + t)|_{t = 0}` is the drift. This file defines the configuration
space with its Lebesgue–Poisson measure, the state space `E = L¹(λ)`, the domain
`D(A) = W ∩ E_m` of the generator, its graph, classical solutions, the weighted norms
`‖f‖_{α,σ}` and the honesty threshold `m₀`; the well-posedness theorem itself is in
`WantedExt.Biology.CancerGenomics.DriftDivisionFokkerPlanckWanted`.

## Conventions

* A configuration of `n` cells is represented by its labelled traits: a pair `⟨n, x⟩` with
  `x : Fin n → ℝ`. A function of configurations is a function of labelled configurations that is
  symmetric in the labels (formula (3.8) of the source); labelled configurations with a negative
  trait carry no `λ`-mass (`ae_mem_orthant`).
* The Lebesgue–Poisson measure is `λ = ∑_n (1 / n!) · Lebesgue on [0, ∞)^n`, as in formula (3.9):
  its integrals are `f(∅) + ∑_{n ≥ 1} (1/n!) ∫_{[0,∞)^n} f(x₁, …, xₙ) dx`.
* The state space is `L¹(λ)` on labelled configurations; the domain of the generator consists of
  classes with symmetric representatives.
* Membership in `W` is expressed through a representative, by the conditions that Remark 3.1 and
  formula (3.14) of the source state for the elements of `W`: a symmetric function, absolutely
  continuous along almost every line in the first trait on `[0, ∞)`, with integrable partial
  derivative, and with the series of formula (3.14), in its second expression, finite. Its values
  with one trait equal to `0` are the boundary values that the division term uses.
* Partial derivatives are classical derivatives (`deriv`) of the representative along coordinate
  lines.

## Main definitions

* `LabelledConfig`, `orthant`, `lebesguePoisson`, `StateSpace`: configurations, `λ` and
  `E = L¹(λ)`.
* `DaughterDensity`, `DaughterDensity.cycleLaw`, `DaughterDensity.extinctionThreshold`: the
  daughter-trait density `G`, the law of its marginal `g` and the threshold `m_*`.
* `DaughterDensity.DecayBound`, `honestyThreshold`, `stabilityThreshold`: condition (3.21) and
  the thresholds `m₀` and `m₁ = max {m₀, m_*}`.
* `partialDeriv`, `drift`, `deathInflow`, `divisionInflow`, `generatorApply`: the terms of `L`.
* `IsRegularRepresentative`, `HasFiniteMoment`, `InDomain`, `IsInitialDensity`: the domain
  `D(A) = W ∩ E_m` and the initial densities `D₁⁺(A)`.
* `generatorGraph`, `IsClassicalSolution`: the graph of `L` on `D(A)` and classical solutions.
* `weight`, `weightedNorm`, `expectedSize`: the weight `w_{σ,α}`, the norm `‖f‖_{α,σ}` and the
  expected number of cells.

## Main results

* `lintegral_lebesguePoisson`: integrals against `λ` are formula (3.9).
* `DaughterDensity.isProbabilityMeasure_cycleLaw`, `DaughterDensity.cycleLaw_Iic_zero`,
  `DaughterDensity.extinctionThreshold_spec`: the marginal of `G` is a cycle-length law, with a
  positive extinction threshold.
* `expectedSize_le_weightedNorm`, `weightedNorm_lt_top`: `σ N(f) ≤ ‖f‖_{α,σ}`, and
  `‖f‖_{α,σ} < ∞` on `E_m`.

## References

* Y. Kozitsky and K. Pilorz, *Modeling tumor growth: a simple individual-based model and its
  analysis*, arXiv:2003.09342 (2020), Sections 3.2–3.4, formulas (3.8)–(3.31).
  <https://arxiv.org/abs/2003.09342>
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

open Domains.Biology.CancerGenomics.DriftDivisionThreshold

/-! ### Configurations and the Lebesgue–Poisson measure -/

/-- **Labelled configurations of tumour cells.** The pairs $\langle n, x\rangle$ of a number
$n \in \mathbb N$ of cells and their traits $x = (x_1, \dots, x_n) \in \mathbb R^n$ (here
`Fin n → ℝ`), with the σ-algebra of the disjoint union of the spaces $\mathbb R^n$. A finite
configuration $\gamma = \{x_1, \dots, x_n\} \subset [0, \infty)$ of distinct traits is represented
by each of its labellings; $n = |\gamma|$ is its number of cells.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.2, formula (3.8),
<https://arxiv.org/abs/2003.09342>. -/
abbrev LabelledConfig : Type := Σ n : ℕ, Fin n → ℝ

/-- **Nonnegative orthant.** The set $[0, \infty)^n$ of trait vectors $x \in \mathbb R^n$ with
$x_i \ge 0$ for every $i$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.2,
<https://arxiv.org/abs/2003.09342>. -/
def orthant (n : ℕ) : Set (Fin n → ℝ) :=
  univ.pi fun _ => Ici 0

/-- **Lebesgue–Poisson measure.** The measure $\lambda$ on labelled configurations whose part on
configurations of $n$ cells is $\frac{1}{n!}$ times Lebesgue measure on $[0, \infty)^n$, so that
(`lintegral_lebesguePoisson`)

$$\int F\,d\lambda = F(\emptyset) + \sum_{n \ge 1} \frac{1}{n!} \int_{[0,\infty)^n}
F(x_1, \dots, x_n)\,dx.$$

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.2, formula (3.9),
<https://arxiv.org/abs/2003.09342>. -/
noncomputable def lebesguePoisson : Measure LabelledConfig :=
  Measure.sum fun n : ℕ =>
    Measure.map (Sigma.mk (β := fun k : ℕ => Fin k → ℝ) n)
      (((n.factorial : ℝ≥0∞)⁻¹) • (volume : Measure (Fin n → ℝ)).restrict (orthant n))

/-- **State space of the drift–division model.** The real Banach space
$E = L^1(\lambda)$ of classes of $\lambda$-integrable functions on labelled configurations, with
norm $\|f\| = \int |f|\,d\lambda$. Probability densities of population states are its positive
elements of norm $1$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.2, formula (3.11),
<https://arxiv.org/abs/2003.09342>. -/
abbrev StateSpace : Type := Lp ℝ 1 lebesguePoisson

private lemma measurable_sigmaMk (n : ℕ) :
    Measurable (Sigma.mk (β := fun k : ℕ => Fin k → ℝ) n) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.1 hs n

private lemma measurableSet_orthant (n : ℕ) : MeasurableSet (orthant n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ici

/-- **Integrals against the Lebesgue–Poisson measure.** For a measurable
$F : \text{labelled configurations} \to [0, \infty]$,
$\int F\,d\lambda = \sum_{n \ge 0} \frac{1}{n!} \int_{[0,\infty)^n} F(\langle n, x\rangle)\,dx$;
the term $n = 0$ is $F(\emptyset)$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.2, formula (3.9),
<https://arxiv.org/abs/2003.09342>. -/
theorem lintegral_lebesguePoisson {F : LabelledConfig → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ γ, F γ ∂lebesguePoisson =
      ∑' n : ℕ, ((n.factorial : ℝ≥0∞)⁻¹) * ∫⁻ x in orthant n, F ⟨n, x⟩ := by
  rw [lebesguePoisson, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_map hF (measurable_sigmaMk n), lintegral_smul_measure, smul_eq_mul]

/-- **Lebesgue–Poisson-almost every configuration has nonnegative traits.** For
$\lambda$-almost every labelled configuration $\langle n, x\rangle$, $x \in [0, \infty)^n$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.2, formula (3.9),
<https://arxiv.org/abs/2003.09342>. -/
theorem ae_mem_orthant : ∀ᵐ γ ∂lebesguePoisson, γ.2 ∈ orthant γ.1 := by
  have hS : MeasurableSet {γ : LabelledConfig | γ.2 ∈ orthant γ.1} :=
    MeasurableSpace.measurableSet_iInf.2 fun n => measurableSet_orthant n
  rw [ae_iff, lebesguePoisson]
  change Measure.sum _ {γ : LabelledConfig | γ.2 ∈ orthant γ.1}ᶜ = 0
  rw [Measure.sum_apply _ hS.compl]
  refine tsum_eq_zero_iff.2 fun n => ?_
  rw [Measure.map_apply (measurable_sigmaMk n) hS.compl, smul_apply,
    Measure.restrict_apply' (measurableSet_orthant n)]
  rw [measure_mono_null (fun x hx => (hx.1 hx.2).elim) measure_empty, smul_zero]

/-! ### The daughter-trait density -/

/-- **Daughter-trait density of the drift–division model.** A function $G(y, z)$ that is a
symmetric probability density of the times to division $(y, z)$ of the two daughters of a
dividing cell: $G \ge 0$, $G$ is measurable on $\mathbb R^2$, $G(y, z) = G(z, y)$,
$G(y, z) = 0$ unless $y, z \ge 0$, and $\iint G(y, z)\,dy\,dz = 1$. The daughters' traits may be
dependent.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.3 (after formula (3.17)),
<https://arxiv.org/abs/2003.09342>. -/
structure DaughterDensity where
  /-- The density $G(y, z)$ of the daughters' times to division. -/
  density : ℝ → ℝ → ℝ
  /-- $G \ge 0$. -/
  nonneg : ∀ y z, 0 ≤ density y z
  /-- $G$ is jointly measurable. -/
  measurable : Measurable (Function.uncurry density)
  /-- $G$ is symmetric in the two daughters. -/
  symm : ∀ y z, density y z = density z y
  /-- $G$ vanishes off $[0, \infty)^2$. -/
  eq_zero_of_neg : ∀ y z, y < 0 ∨ z < 0 → density y z = 0
  /-- $G$ has total mass $1$. -/
  lintegral_eq_one : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (density p.1 p.2) = 1

namespace DaughterDensity

variable (G : DaughterDensity)

/-- **Cycle-length density of the drift–division model.** The marginal
$g(y) = \int G(y, z)\,dz$ of a daughter-trait density $G$, the density of the time to division
of one daughter. As a Bochner integral it is $0$ where $z \mapsto G(y, z)$ is not integrable.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.3 (after formula (3.17)),
<https://arxiv.org/abs/2003.09342>. -/
noncomputable def marginal (y : ℝ) : ℝ :=
  ∫ z, G.density y z

/-- **Cycle-length law of the drift–division model.** The law $g(y)\,dy$ of the time to division
of a newborn cell, for the marginal $g$ of a daughter-trait density $G$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.2), and
Section 3.3 (after formula (3.17)), <https://arxiv.org/abs/2003.09342>. -/
noncomputable def cycleLaw : Measure ℝ :=
  volume.withDensity fun y => ENNReal.ofReal (G.marginal y)

private lemma integrable_density :
    Integrable (fun p : ℝ × ℝ => G.density p.1 p.2) (volume.prod volume) := by
  refine ⟨G.measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := fun p : ℝ × ℝ => G.density p.1 p.2)
    (ae_of_all _ fun p => G.nonneg p.1 p.2)]
  exact G.lintegral_eq_one.trans_lt ENNReal.one_lt_top

/-- **The cycle-length law is a probability law.** For a daughter-trait density $G$ with marginal
$g$, $\int g(y)\,dy = 1$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.3 (after formula (3.17)),
<https://arxiv.org/abs/2003.09342>. -/
theorem isProbabilityMeasure_cycleLaw : IsProbabilityMeasure G.cycleLaw := by
  constructor
  rw [cycleLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ y, ENNReal.ofReal (G.marginal y)
      = ∫⁻ y, ∫⁻ z, ENNReal.ofReal (G.density y z) := by
        refine lintegral_congr_ae ?_
        filter_upwards [G.integrable_density.prod_right_ae] with y hy
        exact ofReal_integral_eq_lintegral_ofReal hy (ae_of_all _ fun z => G.nonneg y z)
    _ = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (G.density p.1 p.2) ∂(volume.prod volume) :=
        (lintegral_prod _ G.measurable.ennreal_ofReal.aemeasurable).symm
    _ = 1 := G.lintegral_eq_one

/-- **Cycle lengths are almost surely positive.** For a daughter-trait density $G$, the law
$g(y)\,dy$ of its marginal gives mass $0$ to $(-\infty, 0]$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.3 (after formula (3.17)),
<https://arxiv.org/abs/2003.09342>. -/
theorem cycleLaw_Iic_zero : G.cycleLaw (Iic 0) = 0 := by
  rw [cycleLaw, withDensity_apply _ measurableSet_Iic,
    ← setLIntegral_congr (Iio_ae_eq_Iic (μ := volume)),
    setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0) (fun y (hy : y < 0) => by
      simp [marginal, G.eq_zero_of_neg y _ (Or.inl hy)])]
  exact lintegral_zero

/-- **Extinction threshold of the drift–division model.** For a daughter-trait density $G$ with
marginal $g$, the death rate $m_* > 0$ with $2\int_0^\infty e^{-m_*y} g(y)\,dy = 1$
(`extinctionThreshold_spec`).

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.4), and
Section 3.4 (before formula (3.31)), <https://arxiv.org/abs/2003.09342>. -/
noncomputable def extinctionThreshold : ℝ :=
  DriftDivisionThreshold.extinctionThreshold G.cycleLaw

/-- **The extinction threshold of the model is positive and solves the threshold equation.** For a
daughter-trait density $G$ with marginal $g$, $m_* > 0$ and
$2\int_0^\infty e^{-m_*y} g(y)\,dy = 1$; a death rate $m \ge 0$ satisfies $m > m_*$ iff
$2\int_0^\infty e^{-my} g(y)\,dy < 1$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eqs. (3.3) and (3.4),
<https://arxiv.org/abs/2003.09342>. -/
theorem extinctionThreshold_spec :
    0 < G.extinctionThreshold ∧ meanOffspring G.cycleLaw G.extinctionThreshold = 1 ∧
      ∀ m, 0 ≤ m → (G.extinctionThreshold < m ↔ meanOffspring G.cycleLaw m < 1) := by
  have := G.isProbabilityMeasure_cycleLaw
  exact ⟨extinctionThreshold_pos G.cycleLaw_Iic_zero,
    (meanOffspring_extinctionThreshold G.cycleLaw_Iic_zero).2,
    fun m hm => extinctionThreshold_lt_iff G.cycleLaw_Iic_zero hm⟩

/-- **Power decay bound on the daughter-trait density.** For constants $b$ and $\beta$, the
condition $G(y, z) \le b\,[\psi_{\beta+1}(y)\psi_\beta(z) + \psi_\beta(y)\psi_{\beta+1}(z)]$ for
all $y, z \ge 0$, where $\psi_\beta(y) = (1 + y)^{-\beta}$ (`decay`). The source assumes it with
$b > 0$ and $\beta \ge 3$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.3, formula (3.21),
<https://arxiv.org/abs/2003.09342>. -/
def DecayBound (b β : ℝ) : Prop :=
  ∀ y z, 0 ≤ y → 0 ≤ z → G.density y z ≤
    b * ((1 + y) ^ (-(β + 1)) * (1 + z) ^ (-β) + (1 + y) ^ (-β) * (1 + z) ^ (-(β + 1)))

end DaughterDensity

/-- **Honesty threshold of the drift–division model.** For the constants $b$ and $\beta$ of the
decay bound (3.21), the death rate $m_0 = \frac{(\beta - 1)(b - \beta)}{2\beta - 5}$ if
$b > \beta$, and $m_0 = 0$ otherwise. The source uses it for $\beta \ge 3$, where
$2\beta - 5 \ge 1$; for other $\beta$ the formula is evaluated as written, with Lean's convention
$x / 0 = 0$ at $\beta = 5/2$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.4, formula (3.30),
<https://arxiv.org/abs/2003.09342>. -/
noncomputable def honestyThreshold (b β : ℝ) : ℝ :=
  if β < b then (β - 1) * (b - β) / (2 * β - 5) else 0

/-- **Stability threshold of the drift–division model.** For a daughter-trait density $G$ and the
constants $b$, $\beta$ of the decay bound (3.21), the death rate
$m_1 = \max\{m_0, m_*\}$ of the honesty threshold $m_0$ and the extinction threshold $m_*$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.4, formula (3.31),
<https://arxiv.org/abs/2003.09342>. -/
noncomputable def stabilityThreshold (G : DaughterDensity) (b β : ℝ) : ℝ :=
  max (honestyThreshold b β) G.extinctionThreshold

/-! ### The generator -/

/-- **Partial derivative in one trait.** For a function $u$ of labelled configurations, the
classical derivative $\frac{\partial}{\partial x_i} u(\langle n, x\rangle)$ of
$s \mapsto u(\langle n, x_1, \dots, x_{i-1}, s, x_{i+1}, \dots, x_n\rangle)$ at $s = x_i$, which is
$0$ where that derivative does not exist (Lean's `deriv`).

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.2, formula (3.12),
<https://arxiv.org/abs/2003.09342>. -/
noncomputable def partialDeriv (u : LabelledConfig → ℝ) (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    ℝ :=
  deriv (fun s => u ⟨n, Function.update x i s⟩) (x i)

/-- **Drift term of the generator.** For a function $u$ of labelled configurations,
$(Du)(\langle n, x\rangle) = \sum_{i=1}^n \frac{\partial}{\partial x_i} u(\langle n, x\rangle)$,
with the classical partial derivatives `partialDeriv`: the operator $D$ of formula (3.12), which
the source also writes as $\frac{d}{dt} u(\gamma_t)$ at $t = 0$ for the shift
$\gamma_t = \{x + t : x \in \gamma\}$. It describes aging, the drift of each time to division
towards $0$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.2, formulas (3.12) and
(3.13), <https://arxiv.org/abs/2003.09342>. -/
noncomputable def drift (u : LabelledConfig → ℝ) (γ : LabelledConfig) : ℝ :=
  ∑ i, partialDeriv u γ.1 i γ.2

/-- **Death inflow term of the generator.** For a function $u$ of labelled configurations,
$\int_0^\infty u(\gamma \cup x)\,dx$, with $\gamma \cup x$ the configuration
$\langle n + 1, (x, x_1, \dots, x_n)\rangle$: the density flowing into $\gamma$ when a cell of
$\gamma \cup x$ dies. The generator multiplies it by the death rate $m$. The Bochner integral is
$0$ when $x \mapsto u(\gamma \cup x)$ is not integrable on $[0, \infty)$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.3, formulas (3.20) and
(3.22) (the operator $B_2$), <https://arxiv.org/abs/2003.09342>. -/
noncomputable def deathInflow (u : LabelledConfig → ℝ) (γ : LabelledConfig) : ℝ :=
  ∫ x in Ici 0, u ⟨γ.1 + 1, Fin.cons x γ.2⟩

/-- **Division inflow term of the generator.** For a function $G$ of two traits and a function $u$
of labelled configurations of $n$ cells with traits $x_1, \dots, x_n$, the sum over ordered pairs
$i \ne j$ of labels of
$G(x_i, x_j)\,u(\langle n - 1, (0, \text{the other } n - 2 \text{ traits})\rangle)$, and $0$ on
configurations of fewer than $2$ cells. The source writes this term as

$$2\sum_{\{x, y\} \subset \gamma} G(x, y)\,u(\gamma \setminus \{x, y\} \cup 0),$$

a sum over unordered pairs; here the pairs $(i, j)$ and $(j, i)$ are separate terms. It is the
density flowing into $\gamma$ when a cell of $\gamma \setminus \{x, y\} \cup 0$ at trait $0$
divides into daughters with traits $x$ and $y$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.3, formulas (3.20) and
(3.22) (the operator $B_1$), <https://arxiv.org/abs/2003.09342>. -/
noncomputable def divisionInflow (G : ℝ → ℝ → ℝ) (u : LabelledConfig → ℝ) :
    LabelledConfig → ℝ
  | ⟨k + 2, x⟩ => ∑ i : Fin (k + 2), ∑ j : Fin (k + 1),
      G (x i) (Fin.removeNth i x j) *
        u ⟨k + 1, Fin.cons 0 (Fin.removeNth j (Fin.removeNth i x))⟩
  | _ => 0

/-- **Fokker–Planck generator of the drift–division model.** For a daughter-trait density $G$, a
death rate $m$ and a function $u$ of labelled configurations,

$$(Lu)(\gamma) = (Du)(\gamma) + m\int_0^\infty u(\gamma \cup x)\,dx - m|\gamma|\,u(\gamma) +
2\sum_{\{x, y\} \subset \gamma} G(x, y)\,u(\gamma \setminus \{x, y\} \cup 0):$$

drift, death inflow, death outflow and division inflow (`drift`, `deathInflow`,
`divisionInflow`).

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.3, formulas (3.20) and
(3.22), <https://arxiv.org/abs/2003.09342>. -/
noncomputable def generatorApply (G : DaughterDensity) (m : ℝ) (u : LabelledConfig → ℝ)
    (γ : LabelledConfig) : ℝ :=
  drift u γ + m * deathInflow u γ - m * γ.1 * u γ + divisionInflow G.density u γ

/-! ### The domain of the generator -/

/-- **Regular representative of a Sobolev-type density.** A function $u$ of labelled
configurations is a regular representative of $f$ when: $u = f$ $\lambda$-almost everywhere; $u$
is symmetric in the labels; for every $n \ge 0$ and almost every $x \in [0, \infty)^{n+1}$, the
function $y \mapsto u(\langle n + 1, (y, x_2, \dots, x_{n+1})\rangle)$ is absolutely continuous
on $[0, \infty)$, in the form
$u(y, x_2, \dots) = u(0, x_2, \dots) + \int_0^y \partial_1 u(s, x_2, \dots)\,ds$ for all
$y \ge 0$; $\partial_1 u$ is integrable on $[0, \infty)^{n+1}$ for every $n$; and

$$\sum_{n \ge 0} \frac{1}{n!} \int_{[0,\infty)^{n+1}}
|\partial_1 u(\langle n + 1, x\rangle)|\,dx < \infty.$$

These are the conditions that Remark 3.1 and formula (3.14) of the source state for the elements
of its space $W$ (densities whose components lie in the symmetric Sobolev spaces
$W^{1,1}_{n,s}$), written in the first trait for a symmetric representative; the series is the
second expression of formula (3.14). The values of $u$ with one trait equal to $0$ are the
boundary values that the division term uses.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.2, Remark 3.1 and formula
(3.14), <https://arxiv.org/abs/2003.09342>. -/
structure IsRegularRepresentative (u : LabelledConfig → ℝ) (f : LabelledConfig → ℝ) : Prop where
  /-- $u$ represents $f$. -/
  ae_eq : f =ᵐ[lebesguePoisson] u
  /-- $u$ is symmetric in the labels. -/
  symm : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), u ⟨n, x ∘ σ⟩ = u ⟨n, x⟩
  /-- $u$ is absolutely continuous on almost every line in the first trait. -/
  line : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (orthant (n + 1))), ∀ y : ℝ, 0 ≤ y →
    u ⟨n + 1, Function.update x 0 y⟩ = u ⟨n + 1, Function.update x 0 0⟩ +
      ∫ s in (0 : ℝ)..y, partialDeriv u (n + 1) 0 (Function.update x 0 s)
  /-- The partial derivative in the first trait is integrable. -/
  integrable : ∀ n : ℕ, Integrable (partialDeriv u (n + 1) 0) (volume.restrict (orthant (n + 1)))
  /-- The series of formula (3.14) converges. -/
  summable : ∑' n : ℕ, ((n.factorial : ℝ≥0∞)⁻¹) *
    ∫⁻ x in orthant (n + 1), ‖partialDeriv u (n + 1) 0 x‖ₑ ≠ ⊤

/-- **Finite first moment of a density.** For a death rate $m$ and a function $f$ of labelled
configurations, $\int |f(\gamma)|\,(1 + m|\gamma|)\,\lambda(d\gamma) < \infty$: $f$ lies in the
weighted space $E_m = L^1((1 + m|\gamma|)\,d\lambda)$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.3, formulas (3.23) and
(3.24), <https://arxiv.org/abs/2003.09342>. -/
def HasFiniteMoment (m : ℝ) (f : LabelledConfig → ℝ) : Prop :=
  ∫⁻ γ, ENNReal.ofReal (1 + m * γ.1) * ‖f γ‖ₑ ∂lebesguePoisson ≠ ⊤

/-- **Domain of the generator of the drift–division model.** For a death rate $m$, a state
$f \in E$ lies in $D(A) = W \cap E_m$: it has a regular representative
(`IsRegularRepresentative`) and a finite first moment (`HasFiniteMoment`).

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.3, formula (3.27),
<https://arxiv.org/abs/2003.09342>. -/
def InDomain (m : ℝ) (f : StateSpace) : Prop :=
  (∃ u, IsRegularRepresentative u f) ∧ HasFiniteMoment m f

/-- **Positive state.** A state $f \in E$ is positive, $f \in E^+$, when $f \ge 0$
$\lambda$-almost everywhere.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.2 (after formula (3.10)),
<https://arxiv.org/abs/2003.09342>. -/
def IsPositive (f : StateSpace) : Prop :=
  ∀ᵐ γ ∂lebesguePoisson, 0 ≤ f γ

/-- **Initial probability density in the domain.** For a death rate $m$, a state $f \in E$ lies
in $D^+_1(A) = \{f \in D(A) \cap E^+ : \|f\| = 1\}$: a probability density with respect to
$\lambda$ that lies in the domain $D(A)$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.3, formula (3.27), and
Theorem 3.3, <https://arxiv.org/abs/2003.09342>. -/
def IsInitialDensity (m : ℝ) (f : StateSpace) : Prop :=
  InDomain m f ∧ IsPositive f ∧ ‖f‖ = 1

/-- **Graph of the Fokker–Planck generator on its domain.** For a daughter-trait density $G$ and a
death rate $m$, the set of pairs $(f, h) \in E \times E$ such that $f$ has a finite first moment
and a regular representative $u$ with $h = Lu$ $\lambda$-almost everywhere (`generatorApply`):
the graph of $L = A + B$ on $D(A) = W \cap E_m$. The closure $\bar L$ of the source is the
operator whose graph is the closure of this set in $E \times E$, when that closure is the graph of
an operator.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.3, formulas (3.20),
(3.22) and (3.27), and Section 3.4, <https://arxiv.org/abs/2003.09342>. -/
def generatorGraph (G : DaughterDensity) (m : ℝ) : Set (StateSpace × StateSpace) :=
  {p | HasFiniteMoment m p.1 ∧ ∃ u, IsRegularRepresentative u p.1 ∧
    (p.2 : LabelledConfig → ℝ) =ᵐ[lebesguePoisson] generatorApply G m u}

/-- **Classical solution of the Fokker–Planck equation.** For a daughter-trait density $G$ and a
death rate $m$, a path $t \mapsto f_t \in E$ is a classical solution of
$\frac{d}{dt} f_t = \bar L f_t$ on $[0, \infty)$ when there is $f' : \mathbb R \to E$,
continuous on $[0, \infty)$, such that for every $t \ge 0$, $f'_t$ is the derivative of $f$ at
$t$ within $[0, \infty)$ (one-sided at $t = 0$) and $(f_t, f'_t)$ lies in the closure of the
graph of $L$ on $D(A)$ (`generatorGraph`); when that closure is the graph of the closure
$\bar L$, this says that $f_t$ lies in the domain of $\bar L$ and $f'_t = \bar L f_t$. The
initial condition $f_0$ is imposed separately.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.4 (before Theorem 3.3),
<https://arxiv.org/abs/2003.09342>. -/
def IsClassicalSolution (G : DaughterDensity) (m : ℝ) (f : ℝ → StateSpace) : Prop :=
  ∃ f' : ℝ → StateSpace, ContinuousOn f' (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt f (f' t) (Ici 0) t ∧ (f t, f' t) ∈ closure (generatorGraph G m)

/-! ### Weighted norms -/

/-- **Weight of a configuration.** For constants $\sigma$ and $\alpha$, the function
$w_{\sigma,\alpha}(\gamma) = 1 + \sigma|\gamma| + \sum_{x \in \gamma} e^{-\alpha x}$ of labelled
configurations.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.4, formula (3.28),
<https://arxiv.org/abs/2003.09342>. -/
noncomputable def weight (σ α : ℝ) (γ : LabelledConfig) : ℝ :=
  1 + σ * γ.1 + ∑ i, Real.exp (-(α * γ.2 i))

/-- **Weighted norm of a density.** For constants $\sigma$ and $\alpha$ and a function $f$ of
labelled configurations, the number
$\|f\|_{\alpha,\sigma} = \int |f(\gamma)|\,w_{\sigma,\alpha}(\gamma)\,\lambda(d\gamma)$ in
$[0, \infty]$, for the weight $w_{\sigma,\alpha}$ (`weight`).

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.4, formula (3.29),
<https://arxiv.org/abs/2003.09342>. -/
noncomputable def weightedNorm (σ α : ℝ) (f : LabelledConfig → ℝ) : ℝ≥0∞ :=
  ∫⁻ γ, ENNReal.ofReal (weight σ α γ) * ‖f γ‖ₑ ∂lebesguePoisson

/-- **Expected number of cells.** For a function $f$ of labelled configurations,
$N(f) = \int |\gamma|\,|f(\gamma)|\,\lambda(d\gamma) \in [0, \infty]$; for a probability density
$f$ it is the expected number of tumour cells.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.6,
<https://arxiv.org/abs/2003.09342>. -/
noncomputable def expectedSize (f : LabelledConfig → ℝ) : ℝ≥0∞ :=
  ∫⁻ γ, (γ.1 : ℝ≥0∞) * ‖f γ‖ₑ ∂lebesguePoisson

/-- **The weighted norm bounds the expected number of cells.** For $\sigma \ge 0$, every $\alpha$
and every function $f$ of labelled configurations, $\sigma\,N(f) \le \|f\|_{\alpha,\sigma}$. So a
bound $\|f_t\|_{\alpha,\sigma} \le \|f_0\|_{\alpha,\sigma}$ with $\sigma > 0$ bounds the expected
number of cells by $\sigma^{-1}\|f_0\|_{\alpha,\sigma}$ at all times.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.6,
<https://arxiv.org/abs/2003.09342>. -/
theorem expectedSize_le_weightedNorm {σ : ℝ} (hσ : 0 ≤ σ) (α : ℝ) (f : LabelledConfig → ℝ) :
    ENNReal.ofReal σ * expectedSize f ≤ weightedNorm σ α f := by
  refine (lintegral_const_mul_le _ _).trans (lintegral_mono fun γ => ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hσ]
  gcongr
  have : 0 ≤ ∑ i, Real.exp (-(α * γ.2 i)) := Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  simp only [weight]
  linarith

/-- **Densities with a finite first moment have a finite weighted norm.** For a death rate
$m > 0$, constants $\sigma$ and $\alpha \ge 0$, and a function $f$ of labelled configurations in
$E_m$,
$\|f\|_{\alpha,\sigma} < \infty$.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.4, formulas (3.23),
(3.28) and (3.29), <https://arxiv.org/abs/2003.09342>. -/
theorem weightedNorm_lt_top {m σ α : ℝ} (hm : 0 < m) (hα : 0 ≤ α)
    {f : LabelledConfig → ℝ} (hf : HasFiniteMoment m f) : weightedNorm σ α f < ⊤ := by
  set C := max 1 ((σ + 1) / m)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCm : σ + 1 ≤ C * m := (div_le_iff₀ hm).1 (le_max_right _ _)
  have hbound : ∀ᵐ γ ∂lebesguePoisson, ENNReal.ofReal (weight σ α γ) * ‖f γ‖ₑ ≤
      ENNReal.ofReal C * (ENNReal.ofReal (1 + m * γ.1) * ‖f γ‖ₑ) := by
    filter_upwards [ae_mem_orthant] with γ hγ
    rw [← mul_assoc, ← ENNReal.ofReal_mul (zero_le_one.trans hC1)]
    gcongr
    have hsum : ∑ i, Real.exp (-(α * γ.2 i)) ≤ γ.1 := by
      calc ∑ i, Real.exp (-(α * γ.2 i)) ≤ ∑ _i : Fin γ.1, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => Real.exp_le_one_iff.2
              (neg_nonpos.2 (mul_nonneg hα (hγ i (mem_univ i))))
        _ = γ.1 := by simp
    have hn : (0 : ℝ) ≤ γ.1 := Nat.cast_nonneg _
    simp only [weight]
    nlinarith
  calc weightedNorm σ α f
      ≤ ∫⁻ γ, ENNReal.ofReal C * (ENNReal.ofReal (1 + m * γ.1) * ‖f γ‖ₑ) ∂lebesguePoisson :=
        lintegral_mono_ae hbound
    _ = ENNReal.ofReal C * ∫⁻ γ, ENNReal.ofReal (1 + m * γ.1) * ‖f γ‖ₑ ∂lebesguePoisson :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hf)

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
