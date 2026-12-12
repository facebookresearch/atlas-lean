/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import MathlibExt.Probability.Process.PoissonProcessInterarrival

/-!
# Poisson level spacing for decoupled diagonal matrices (statement)

The eigenvalues of a decoupled diagonal matrix `diag(X_1, …, X_N)` with i.i.d. entries are the
entries themselves. Unfolded around a bulk energy `E`, they converge to a homogeneous Poisson
point process of intensity `1`, whose consecutive spacings are i.i.d. with density `e^{-s}`: the
`β = 0` case of level spacing, with no level repulsion.

* `IsLocallyFiniteCounting μ`: the measure `μ` on `ℝ` is a locally finite counting measure.
* `vagueTopology`: the vague topology on measures on `ℝ`, induced by the integrals of the
  compactly supported continuous functions.
* `ConvergesInDistributionVague`: convergence in distribution of random counting measures for
  the vague topology.
* `IsUnitPoissonProcess`: a homogeneous Poisson point process on `ℝ` of intensity `1`.
* `unfoldedProcess`: the locally unfolded eigenvalue point process `∑_k δ_{N ρ(E)(X_k - E)}`.
* `countFrom η a`: the counting process `t ↦ η((a, a + t])` of the points to the right of `a`,
  whose interarrival times (`ProbabilityTheory.PoissonProcess.interarrival`) are the distances
  between consecutive points; the spacing law is Mathlib's `expMeasure 1`, with density
  `gammaPDFReal 1 1`.
-/

@[expose] public section

namespace WantedExt.Probability.PoissonLevelSpacingWanted

open MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonProcess Filter Topology
open scoped ENNReal NNReal CompactlySupported

/-- **Locally finite counting measure.** A measure `μ` on `ℝ` is a locally finite counting
measure if its restriction to every bounded interval `[-T, T]` is a finite sum of Dirac masses,
counted with multiplicity.

Source: introduced here, for the locally finite counting measures on `ℝ` of G. Last and
M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks, Cambridge University Press (2017),
Chapter 2 and Definition 2.11. -/
def IsLocallyFiniteCounting (μ : Measure ℝ) : Prop :=
  ∀ T : ℝ, ∃ a : Multiset ℝ, μ.restrict (Set.Icc (-T) T) = (a.map Measure.dirac).sum

/-- **Vague topology.** The topology on measures on `ℝ` induced by the maps `μ ↦ ∫ f dμ` for the
compactly supported continuous functions `f : ℝ → ℝ`: a net of measures converges vaguely when
all these integrals converge.

Source: introduced here, for the vague topology on locally finite counting measures on `ℝ` in
which the page states its convergence; the page cites M. L. Mehta, *Random Matrices*, 3rd ed.,
Academic Press (2004), Chapter 16, and P. J. Forrester, *Log-Gases and Random Matrices*, Princeton
University Press (2010), Chapter 8, whose locators are not checked here. -/
@[instance_reducible]
noncomputable def vagueTopology : TopologicalSpace (Measure ℝ) :=
  TopologicalSpace.induced (fun μ (f : ℝ →C_c ℝ) => ∫ x, f x ∂μ) inferInstance

/-- **Convergence in distribution for the vague topology.** Random measures `ξ N` on a
probability space `(Ω, P)` converge in distribution to a random measure `η` on `(Ω', P')` when,
for every bounded real function `F` on measures that is continuous on the locally finite counting
measures for the vague topology, `𝔼 F(ξ N) → 𝔼 F(η)`: the laws of the `ξ N` converge weakly to
the law of `η` in the vague topology on locally finite counting measures.

Source: introduced here, for the weak convergence of point processes that the page states; the
page cites M. L. Mehta, *Random Matrices*, 3rd ed., Academic Press (2004), Chapter 16, and
P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010), Chapter 8,
whose locators are not checked here. -/
def ConvergesInDistributionVague {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (ξ : ℕ → Ω → Measure ℝ) (P' : Measure Ω') (η : Ω' → Measure ℝ) : Prop :=
  ∀ F : Measure ℝ → ℝ, (∃ C : ℝ, ∀ μ, |F μ| ≤ C) →
    @ContinuousOn _ _ vagueTopology _ F {μ | IsLocallyFiniteCounting μ} →
      Tendsto (fun N => ∫ ω, F (ξ N ω) ∂P) atTop (𝓝 (∫ ω', F (η ω') ∂P'))

/-- **Homogeneous Poisson point process of intensity `1`.** A random measure `η` on `ℝ`, defined
on a probability space `(Ω', P')`, is a homogeneous Poisson point process of intensity `1` when
almost every `η ω` is a locally finite counting measure, the count `η(A)` of every bounded
measurable set `A` has the Poisson law of mean `|A|`, its Lebesgue measure, and the counts of
pairwise disjoint bounded measurable sets are independent.

Source: G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks, Cambridge
University Press (2017), Definition 3.1 (Poisson processes) and Section 7.1 (homogeneous Poisson
processes, of intensity measure a multiple of Lebesgue measure), for the intensity measure Lebesgue
measure on `ℝ`; the counts are required on the bounded sets, the others being determined by them. -/
def IsUnitPoissonProcess {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (η : Ω' → Measure ℝ) : Prop :=
  IsProbabilityMeasure P' ∧ AEMeasurable η P' ∧
    (∀ᵐ ω ∂P', IsLocallyFiniteCounting (η ω)) ∧
    (∀ A : Set ℝ, MeasurableSet A → Bornology.IsBounded A →
      HasLaw (fun ω => η ω A)
        ((poissonMeasure (volume A).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞))) P') ∧
    (∀ (m : ℕ) (A : Fin m → Set ℝ), (∀ j, MeasurableSet (A j) ∧ Bornology.IsBounded (A j)) →
      Pairwise (fun j k => Disjoint (A j) (A k)) → iIndepFun (fun j ω => η ω (A j)) P')

/-- **Locally unfolded eigenvalue point process.** For a function `ρ`, an energy `E`, random
variables `X 1, X 2, …` and `N : ℕ`, the random counting measure
`Ξ_N^{(E)} = ∑_{k=1}^N δ_{N ρ(E) (X_k - E)}`: the eigenvalues `X_1, …, X_N` of the decoupled
diagonal matrix `diag(X_1, …, X_N)`, centred at `E` and scaled by `N ρ(E)`.

Source: M. L. Mehta, *Random Matrices*, 3rd ed., Academic Press (2004), Section 1.5 and
Chapter 16; P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010),
Section 1.3 and Chapter 8. These locators are the page's own and are not checked here. -/
noncomputable def unfoldedProcess {Ω : Type*} (ρ : ℝ → ℝ) (E : ℝ) (X : ℕ → Ω → ℝ) (N : ℕ)
    (ω : Ω) : Measure ℝ :=
  ∑ k ∈ Finset.Icc 1 N, Measure.dirac ((N : ℝ) * ρ E * (X k ω - E))

/-- **Counting process to the right of a reference point.** For random measures `η` on `ℝ` and a
real `a`, the counting process `t ↦ η((a, a + t])`, `t ≥ 0`, read as a natural number (`0` where the
count is infinite). For a locally finite counting measure its hitting times are the distances from
`a` to the points to its right, in increasing order, so its interarrival times
(`ProbabilityTheory.PoissonProcess.interarrival`) after the first are the spacings between
consecutive points to the right of `a`.

Source: introduced here, for the arrival times `T_n` of a point process on the half-line of
G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks, Cambridge University
Press (2017), Section 7.1, applied to the points to the right of `a`. -/
noncomputable def countFrom {Ω' : Type*} (η : Ω' → Measure ℝ) (a : ℝ) : ℝ≥0 → Ω' → ℕ :=
  fun t ω => ⌊(η ω (Set.Ioc a (a + t))).toReal⌋₊

/-- **Exponential gap density for decoupled diagonal matrices (β = 0).** When all off-diagonal
couplings vanish in an $N \times N$ diagonal matrix $H_0 = \operatorname{diag}(X_1, \dots, X_N)$
with i.i.d. smooth-density entries ($\beta = 0$), the locally unfolded bulk eigenvalues converge
to a unit-intensity Poisson point process whose consecutive spacing density is
$p_{\mathrm{Poi}}(s) = e^{-s}$ with $p_{\mathrm{Poi}}(0) = 1 > 0$.

Let $X_1, X_2, \dots$ be i.i.d. real random variables with common probability density
$\rho : \mathbb{R} \to [0, \infty)$ that is continuous and strictly positive at a bulk energy
$E \in \mathbb{R}$ ($\rho(E) > 0$), and form the $N \times N$ decoupled diagonal matrix
$H_{0,N} := \operatorname{diag}(X_1, \dots, X_N)$, whose eigenvalues are $X_1, \dots, X_N$. Consider
the locally unfolded eigenvalue point process around $E$,
$\Xi_N^{(E)} := \sum_{k=1}^N \delta_{N \rho(E)(X_k - E)}$ (`unfoldedProcess`).

1. **Poisson point process limit:** a homogeneous Poisson point process $\Pi$ on $\mathbb{R}$ of
   intensity $1$ exists (`IsUnitPoissonProcess`), and as $N \to \infty$, $\Xi_N^{(E)}$ converges
   weakly, in the vague topology on locally finite counting measures on $\mathbb{R}$, to every such
   process (`ConvergesInDistributionVague`).
2. **Exponential consecutive spacing density:** for every such process $\Pi$ and every reference
   point $a \in \mathbb{R}$, the spacings between consecutive points of $\Pi$ to the right of $a$,
   the interarrival times after the first of the counting process $t \mapsto \Pi((a, a + t])$
   (`countFrom`, `ProbabilityTheory.PoissonProcess.interarrival`), are i.i.d.
   $\operatorname{Exp}(1)$ (`expMeasure 1`), with normalized gap density
   $p_{\mathrm{Poi}}(s) = e^{-s}$ on $s \ge 0$, the exponential density `gammaPDFReal 1 1`,
   satisfying
   $\int_0^\infty p_{\mathrm{Poi}}(s)\, ds = 1$, $\int_0^\infty s\, p_{\mathrm{Poi}}(s)\, ds = 1$,
   and $p_{\mathrm{Poi}}(0) = 1 > 0$.

Thus, unlike the quadratic repulsion $p_{\mathrm{GUE}}(s) \sim (32/\pi^2) s^2$ induced by
off-diagonal matrix coupling, independent eigenvalues exhibit level clustering with maximum density
at zero spacing.

The reference point $a$ makes the statement about consecutive spacings precise: the spacing that
contains $a$ is not among them, as its length is the sum of the two independent
$\operatorname{Exp}(1)$ distances from $a$ to the nearest points on either side. The density
$\rho$ is measurable, as a probability density, and the entries are indexed from $1$; `X 0` is
not used.

Source: M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Academic Press
(2004), Chapter 1, Section 1.5 and Chapter 16; P. J. Forrester, *Log-Gases and Random Matrices*,
London Mathematical Society Monographs 34, Princeton University Press (2010), Chapter 1,
Section 1.3 and Chapter 8. These locators are the page's own: neither book could be read, so they
are not checked here.

Source of the spacing clause: G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS
Textbooks, Cambridge University Press (2017), Theorem 7.2 (interval theorem), for the homogeneous
Poisson process of rate $1$ on $[0, \infty)$ obtained from $\Pi$ by restricting it to
$(a, \infty)$ (Theorem 5.2) and shifting by $-a$ (Theorem 5.1). -/
public theorem_wanted decoupledDiagonal_poissonLevelSpacing :
    (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (η : Ω' → Measure ℝ),
      IsUnitPoissonProcess P' η) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → ℝ) (ρ : ℝ → ℝ) (E : ℝ), Measurable ρ → (∀ x, 0 ≤ ρ x) →
      iIndepFun X P → (∀ k, HasLaw (X k) (volume.withDensity fun x => ENNReal.ofReal (ρ x)) P) →
      ContinuousAt ρ E → 0 < ρ E →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (η : Ω' → Measure ℝ),
        IsUnitPoissonProcess P' η →
          ConvergesInDistributionVague P (unfoldedProcess ρ E X) P' η) ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (η : Ω' → Measure ℝ),
      IsUnitPoissonProcess P' η → ∀ a : ℝ,
        iIndepFun (fun k ω => interarrival (countFrom η a) (k + 1) ω) P' ∧
        ∀ k, HasLaw (fun ω => interarrival (countFrom η a) (k + 1) ω) (expMeasure 1) P') ∧
    (∀ s : ℝ, 0 ≤ s → gammaPDFReal 1 1 s = Real.exp (-s)) ∧
    (∫ s in Set.Ici (0 : ℝ), gammaPDFReal 1 1 s) = 1 ∧
    (∫ s in Set.Ici (0 : ℝ), s * gammaPDFReal 1 1 s) = 1 ∧
    gammaPDFReal 1 1 0 = 1 ∧ 0 < gammaPDFReal 1 1 0

end WantedExt.Probability.PoissonLevelSpacingWanted
