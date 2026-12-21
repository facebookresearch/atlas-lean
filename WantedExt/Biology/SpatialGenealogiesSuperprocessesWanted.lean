/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Spatial genealogies and superprocesses

Target statements for seven theorems on spatial population models, pedigrees, superprocesses
and their genealogies:

1. **Felsenstein's pain in the torus:** a critical branching random walk with `Poisson(1)`
   offspring and Gaussian dispersal, started from a homogeneous Poisson field, keeps its mean
   density but its local counts have variance growing like `√t` (`d = 1`) and `log t`
   (`d = 2`), and it goes locally extinct in `d ≤ 2`; every finite family dies out.
2. **Chang's theorem** on the times back to the most recent common ancestor (`≈ log₂ n`) and
   to the identical ancestors point (`≈ (1 + ζ) log₂ n`, `1 + ζ ≈ 1.77`) of a biparental pedigree.
3. **Perkins's disintegration theorem:** conditionally on its total-mass path, normalized
   super-Brownian motion solves the time-inhomogeneous Fleming–Viot martingale problem with
   resampling rate `γ / m_t`.
4. **Iscoe's compact range and the dimension of the support of super-Brownian motion:** the
   closed range is compact, and in `d ≥ 2` the closed support at a fixed time has Hausdorff
   dimension `2`.
5. **Bertoin–Le Gall flows of bridges:** for every finite `Λ` on `[0, 1]` there is a flow of
   bridges whose backward genealogy is the `Λ`-coalescent and whose forward type distribution
   solves the `Λ`-Fleming–Viot martingale problem.
6. **Mueller–Mytnik–Quastel:** the front of the stochastic Fisher–KPP equation with
   Wright–Fisher noise of size `ε` moves at speed `2 - π² / (log ε⁻²)² + o((log ε⁻²)⁻²)`.
7. **Sawyer's stepping-stone dichotomy:** in the neutral stepping-stone model on `ℤ^d`, two
   genes become identical in state with probability tending to `1` in `d ≤ 2`, and differ with
   a positive limiting probability in `d ≥ 3`.

Sources:
- J. Felsenstein, *A pain in the torus: some difficulties with models of isolation by distance*,
  Amer. Nat. 109 (1975), 359–368.
- O. Kallenberg, *Stability of critical cluster fields*, Math. Nachr. 77 (1977), 7–43.
- J. T. Chang, *Recent common ancestors of all present-day individuals*, Adv. Appl. Probab. 31
  (1999), 1002–1026.
- E. A. Perkins, *Conditional Dawson–Watanabe processes and Fleming–Viot processes*, Seminar on
  Stochastic Processes 1991, Progr. Probab. 29, Birkhäuser, Boston, 1992, 143–156.
- I. Iscoe, *On the supports of measure-valued critical branching Brownian motion*, Ann. Probab.
  16 (1988), 200–221.
- D. A. Dawson and K. J. Hochberg, *The carrying dimension of a stochastic measure diffusion*,
  Ann. Probab. 7 (1979), 693–703.
- E. A. Perkins, *The Hausdorff measure of the closed support of super-Brownian motion*, Ann.
  Inst. H. Poincaré Probab. Statist. 25 (1989), 205–224.
- J. Bertoin and J.-F. Le Gall, *Stochastic flows associated to coalescent processes*, Probab.
  Theory Related Fields 126 (2003), 261–288.
- C. Mueller, L. Mytnik and J. Quastel, *Effect of noise on front propagation in
  reaction-diffusion equations of KPP type*, Invent. Math. 184 (2011), 405–453.
- É. Brunet and B. Derrida, *Shift in the velocity of a front due to a cutoff*, Phys. Rev. E 56
  (1997), 2597–2604.
- S. Sawyer, *Results for the stepping stone model for migration in population genetics*, Ann.
  Probab. 4 (1976), 699–728.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.PopulationGenetics.Coalescent
open scoped NNReal ENNReal

namespace WantedExt.Biology.SpatialGenealogiesSuperprocessesWanted

/-! ## Felsenstein's pain in the torus -/

/-- Whether the individual `(i, u)` of a branching random walk exists. Individuals carry
Ulam–Harris labels: `(i, [])` is the root `i`, and `(i, j :: u)` is the child number `j` of
`(i, u)`, so `u.length` is the generation. A root always exists, and `(i, j :: u)` exists when
`(i, u)` exists and has more than `j` children, `ξ i u ω` being the number of children of
`(i, u)`. -/
def brwAlive {Ω : Type*} (ξ : ℕ → List ℕ → Ω → ℕ) (i : ℕ) : List ℕ → Ω → Prop
  | [], _ => True
  | j :: u, ω => brwAlive ξ i u ω ∧ j < ξ i u ω

/-- The position of the individual `(i, u)` of a branching random walk on `ℝ^d`: the root `i`
sits at `x₀ i ω`, and the child `(i, j :: u)` sits at its parent's position displaced by
`D i (j :: u) ω`. -/
def brwPosition {Ω : Type*} {d : ℕ} (x₀ : ℕ → Ω → Fin d → ℝ)
    (D : ℕ → List ℕ → Ω → Fin d → ℝ) (i : ℕ) : List ℕ → Ω → Fin d → ℝ
  | [], ω => x₀ i ω
  | j :: u, ω => brwPosition x₀ D i u ω + D i (j :: u) ω

/-- The number of roots `x₀ i ω` lying in `A`, in `ℕ∞`. -/
noncomputable def brwRootCount {Ω : Type*} {d : ℕ} (x₀ : ℕ → Ω → Fin d → ℝ)
    (A : Set (Fin d → ℝ)) (ω : Ω) : ℕ∞ :=
  {i : ℕ | x₀ i ω ∈ A}.encard

open scoped Classical in
/-- The number `N_t(A)` of existing generation-`t` individuals of the branching random walk
lying in `A`, in `[0, ∞]`. -/
noncomputable def brwCount {Ω : Type*} {d : ℕ} (x₀ : ℕ → Ω → Fin d → ℝ)
    (ξ : ℕ → List ℕ → Ω → ℕ) (D : ℕ → List ℕ → Ω → Fin d → ℝ) (t : ℕ)
    (A : Set (Fin d → ℝ)) (ω : Ω) : ℝ≥0∞ :=
  ∑' p : {p : ℕ × List ℕ // p.2.length = t},
    if brwAlive ξ p.1.1 p.1.2 ω ∧ brwPosition x₀ D p.1.1 p.1.2 ω ∈ A then 1 else 0

/-- The roots have measurable positions and form a homogeneous Poisson field of intensity `lam`
times Lebesgue measure on `ℝ^d`: for pairwise disjoint Borel sets `A 0, …, A (m - 1)` of finite
volume, the root counts are almost surely finite, independent, and `Poisson(lam * volume (A k))`. -/
def IsPoissonRootField {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) (lam : ℝ≥0)
    (x₀ : ℕ → Ω → Fin d → ℝ) : Prop :=
  (∀ i, Measurable (x₀ i)) ∧
  ∀ (m : ℕ) (A : Fin m → Set (Fin d → ℝ)), (∀ k, MeasurableSet (A k)) →
    (∀ k, volume (A k) < ⊤) → Pairwise (fun k l => Disjoint (A k) (A l)) →
    (∀ k, ∀ᵐ ω ∂P, brwRootCount x₀ (A k) ω ≠ ⊤) ∧
    iIndepFun (fun k ω => (brwRootCount x₀ (A k) ω).toNat) P ∧
    ∀ k, HasLaw (fun ω => (brwRootCount x₀ (A k) ω).toNat)
      (poissonMeasure (lam * (volume (A k)).toNNReal)) P

/-- The branching mechanism of Felsenstein's model: the offspring numbers `ξ i u` are i.i.d.
`Poisson(1)` (critical branching), the coordinates of the displacements `D i u` are i.i.d.
centered Gaussians of variance `σ ^ 2` (dispersal with covariance `σ ^ 2` times the identity),
the offspring numbers are independent of the displacements, and both are independent of the
roots. -/
def IsPoissonGaussianBranching {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (σ : ℝ≥0) (x₀ : ℕ → Ω → Fin d → ℝ) (ξ : ℕ → List ℕ → Ω → ℕ)
    (D : ℕ → List ℕ → Ω → Fin d → ℝ) : Prop :=
  iIndepFun (fun p : ℕ × List ℕ => ξ p.1 p.2) P ∧
  (∀ i u, HasLaw (ξ i u) (poissonMeasure 1) P) ∧
  iIndepFun (fun q : (ℕ × List ℕ) × Fin d => fun ω => D q.1.1 q.1.2 ω q.2) P ∧
  (∀ i u k, HasLaw (fun ω => D i u ω k) (gaussianReal 0 (σ ^ 2)) P) ∧
  IndepFun (fun ω (p : ℕ × List ℕ) => ξ p.1 p.2 ω)
    (fun ω (p : ℕ × List ℕ) => D p.1 p.2 ω) P ∧
  IndepFun (fun ω i => x₀ i ω)
    (fun ω => ((fun p : ℕ × List ℕ => ξ p.1 p.2 ω), (fun p : ℕ × List ℕ => D p.1 p.2 ω))) P

/-- **Felsenstein's pain in the torus** (Felsenstein 1975; local extinction: Kallenberg 1977).
Consider the discrete-generation branching random walk on `ℝ^d` whose roots form a Poisson
field of intensity `lam` (`IsPoissonRootField`), in which every individual independently has a
`Poisson(1)` number of children, each displaced from its parent by an independent centered
Gaussian vector with positive dispersion `σ > 0` and covariance `σ ^ 2` times the identity
(`IsPoissonGaussianBranching`). Let `N_t(A) = brwCount x₀ ξ D t A` be the number of
generation-`t` individuals in a bounded Borel set `A`. Then:

1. (Constant mean density) `∫⁻ N_t(A) dP = lam * volume A` for every `t`.
2. (Clumping in `d = 1`) `Var N_t(A) / √t → lam * (volume A) ^ 2 / (σ * √π)`.
3. (Clumping in `d = 2`) `Var N_t(A) / log t → lam * (volume A) ^ 2 / (4 * π * σ ^ 2)`.
4. (No clumping in `d ≥ 3`) `Var N_t(A)` is bounded in `t`.
5. (Local extinction in `d ≤ 2`) `P (N_t(A) ≠ 0) → 0`.
6. (Extinction of finite populations, as on the torus) almost surely, the family of every root
   has no individual in some generation.

So from any positive-intensity Poisson start (`lam > 0`), no nontrivial stationary, spatially
homogeneous population arises from independent reproduction and positive-dispersion Gaussian
dispersal (`σ > 0`) in `d ≤ 2`. -/
theorem_wanted felsenstein_pain_in_the_torus {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (lam σ : ℝ≥0) (hσ : 0 < σ)
    (x₀ : ℕ → Ω → Fin d → ℝ) (ξ : ℕ → List ℕ → Ω → ℕ) (D : ℕ → List ℕ → Ω → Fin d → ℝ)
    (hroot : IsPoissonRootField P lam x₀) (hbranch : IsPoissonGaussianBranching P σ x₀ ξ D)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    (∀ t : ℕ, ∫⁻ ω, brwCount x₀ ξ D t A ω ∂P = (lam : ℝ≥0∞) * volume A) ∧
    (d = 1 → Tendsto (fun t : ℕ =>
        variance (fun ω => (brwCount x₀ ξ D t A ω).toReal) P / Real.sqrt t) atTop
      (𝓝 ((lam : ℝ) * (volume A).toReal ^ 2 / ((σ : ℝ) * Real.sqrt Real.pi)))) ∧
    (d = 2 → Tendsto (fun t : ℕ =>
        variance (fun ω => (brwCount x₀ ξ D t A ω).toReal) P / Real.log t) atTop
      (𝓝 ((lam : ℝ) * (volume A).toReal ^ 2 / (4 * Real.pi * (σ : ℝ) ^ 2)))) ∧
    (3 ≤ d → ∃ C : ℝ, ∀ t : ℕ,
      variance (fun ω => (brwCount x₀ ξ D t A ω).toReal) P ≤ C) ∧
    (d ≤ 2 → Tendsto (fun t : ℕ => P {ω | brwCount x₀ ξ D t A ω ≠ 0}) atTop (𝓝 0)) ∧
    ∀ᵐ ω ∂P, ∀ i : ℕ, ∃ t : ℕ, ∀ u : List ℕ, u.length = t → ¬ brwAlive ξ i u ω

/-! ## Chang's recent common ancestors and identical ancestors point -/

/-- The genealogical ancestors, `g` generations back, of the present-day individual `j` of a
biparental pedigree on a population of constant size `n`: `par g a k ω` is parent number
`k : Fin 2` (in generation `g + 1`) of individual `a` of generation `g`, generation `0` being
the present. -/
def pedigreeAncestors {Ω : Type*} {n : ℕ} (par : ℕ → Fin n → Fin 2 → Ω → Fin n) (j : Fin n)
    (ω : Ω) : ℕ → Finset (Fin n)
  | 0 => {j}
  | g + 1 =>
    (pedigreeAncestors par j ω g).biUnion fun a => Finset.univ.image fun k => par g a k ω

/-- Chang's time `T_n` back to the most recent common ancestor of all present-day individuals:
the least `g` such that some individual of generation `g` is an ancestor of every present-day
individual (`0` if there is none). -/
noncomputable def pedigreeMRCATime {Ω : Type*} {n : ℕ} (par : ℕ → Fin n → Fin 2 → Ω → Fin n)
    (ω : Ω) : ℕ :=
  sInf {g : ℕ | ∃ i : Fin n, ∀ j : Fin n, i ∈ pedigreeAncestors par j ω g}

/-- Chang's identical ancestors point `U_n`: the least `g` such that every individual of
generation `g` is an ancestor either of all present-day individuals or of none of them (`0` if
there is none). -/
noncomputable def pedigreeIAPTime {Ω : Type*} {n : ℕ} (par : ℕ → Fin n → Fin 2 → Ω → Fin n)
    (ω : Ω) : ℕ :=
  sInf {g : ℕ | ∀ i : Fin n,
    (∀ j : Fin n, i ∈ pedigreeAncestors par j ω g) ∨ ∀ j : Fin n, i ∉ pedigreeAncestors par j ω g}

/-- **Chang's theorem on recent common ancestors** (Chang 1999). For each population size `n`,
let `par n` be a biparental pedigree in which every individual of every generation chooses its
two parents independently and uniformly from the `n` individuals of the previous generation
(sampling with replacement), all choices being independent. Let `ρ ∈ (0, 1)` solve
`ρ = exp (-2 * (1 - ρ))` (the extinction probability `≈ 0.2032` of a Galton–Watson process with
`Poisson(2)` offspring). Then, as `n → ∞`, in probability:

1. `T_n / log₂ n → 1`, where `T_n = pedigreeMRCATime (par n)`;
2. `U_n / log₂ n → 1 + ζ` with `ζ = 1 / log₂ (1 / (2 * ρ)) ≈ 0.77` (Chang's `γ = 2 * ρ`), where
   `U_n = pedigreeIAPTime (par n)`. -/
theorem_wanted chang_recent_common_ancestors {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (par : (n : ℕ) → ℕ → Fin n → Fin 2 → Ω → Fin n)
    (hindep : ∀ n, iIndepFun (fun q : ℕ × Fin n × Fin 2 => par n q.1 q.2.1 q.2.2) P)
    (hunif : ∀ n g a k, HasLaw (par n g a k) (uniformOn Set.univ) P)
    (ρ : ℝ) (hρ1 : ρ < 1) (hρ : ρ = Real.exp (-2 * (1 - ρ))) :
    TendstoInMeasure P (fun n ω => (pedigreeMRCATime (par n) ω : ℝ) / Real.logb 2 n) atTop
      (fun _ => 1) ∧
    TendstoInMeasure P (fun n ω => (pedigreeIAPTime (par n) ω : ℝ) / Real.logb 2 n) atTop
      (fun _ => 1 + 1 / Real.logb 2 (1 / (2 * ρ)))

/-! ## Martingale problems -/

/-- The σ-algebra generated by the values `Z s` of a process for `s ≤ t` (its natural
filtration at time `t`). -/
@[instance_reducible]
def processSigma {Ω β : Type*} [MeasurableSpace β] (Z : ℝ≥0 → Ω → β) (t : ℝ≥0) :
    MeasurableSpace Ω :=
  ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (Z s) inferInstance

/-- `M` is a martingale with respect to the family of σ-algebras `G`: for `s ≤ t`, `M s` is
`G s`-measurable, `M t` is integrable, and `E[M t | G s] = M s` almost surely. For the
increasing families of sub-σ-algebras used below, this is `MeasureTheory.Martingale` for the
filtration they form. -/
def IsMartingaleWrt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℝ≥0 → MeasurableSpace Ω) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ s t : ℝ≥0, s ≤ t → @StronglyMeasurable Ω ℝ _ (G s) (M s) ∧ Integrable (M t) P ∧
    condExp (G s) P (M t) =ᵐ[P] M s

/-! ## Super-Brownian motion -/

/-- The Laplacian `Δφ x = ∑ i, ∂ᵢ² φ x` of `φ : ℝ^d → ℝ`, with `∂ᵢ` the derivative along the
`i`-th coordinate vector. -/
noncomputable def coordLaplacian {d : ℕ} (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single i (1 : ℝ)))
    x (Pi.single i (1 : ℝ))

/-- The process `X_t(φ) - X_0(φ) - ∫₀ᵗ X_s(Δφ / 2) ds` of the super-Brownian martingale
problem, where `X_s(f) = ∫ f dX_s`. -/
noncomputable def superBrownianMart {Ω : Type*} {d : ℕ} (X : ℝ≥0 → Ω → Measure (Fin d → ℝ))
    (φ : (Fin d → ℝ) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ x, φ x ∂(X t ω) - ∫ x, φ x ∂(X 0 ω) -
    ∫ s in (0 : ℝ)..(t : ℝ), ∫ x, coordLaplacian φ x / 2 ∂(X s.toNNReal ω)

/-- `X` is a super-Brownian motion on `ℝ^d` with branching rate `γ` started from `μ₀`, as the
solution of its martingale problem (which determines its law): `X` is a process of finite
measures with `X 0 = μ₀`, measurable for the Giry σ-algebra, with weakly continuous paths
(`t ↦ ∫ f dX_t` is continuous for bounded continuous `f`), and for every `C²` test function
`φ` of compact support both `M_t(φ) = superBrownianMart X φ t` and
`M_t(φ) ^ 2 - γ * ∫₀ᵗ X_s(φ ^ 2) ds` are martingales for the natural filtration of `X`. -/
def IsSuperBrownian {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) (γ : ℝ)
    (μ₀ : Measure (Fin d → ℝ)) (X : ℝ≥0 → Ω → Measure (Fin d → ℝ)) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ t, Measurable (X t)) ∧
  (∀ t ω, IsFiniteMeasure (X t ω)) ∧
  (∀ ω, X 0 ω = μ₀) ∧
  (∀ ω (f : (Fin d → ℝ) → ℝ), Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
    Continuous fun t : ℝ≥0 => ∫ x, f x ∂(X t ω)) ∧
  ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    IsMartingaleWrt P (processSigma X) (superBrownianMart X φ) ∧
    IsMartingaleWrt P (processSigma X) fun t ω =>
      superBrownianMart X φ t ω ^ 2 - γ * ∫ s in (0 : ℝ)..(t : ℝ), ∫ x, φ x ^ 2 ∂(X s.toNNReal ω)

/-- **Perkins's disintegration theorem** (Perkins 1992). Let `X` be a super-Brownian motion on
`ℝ^d` with branching rate `γ` started from a finite measure `μ₀`, with total mass
`m_t = X_t(ℝ^d)` and normalized process `Y_t(f) = X_t(f) / m_t`. Conditionally on the whole
total-mass path `(m_t)`, the normalized process is a time-inhomogeneous Fleming–Viot process with
Brownian motion and resampling rate `γ / m_t`. In the Lean statement, conditioning on the mass
path is expressed by the initially enlarged filtration `G_t = σ(m_s : s ≥ 0) ∨ σ(X_s : s ≤ t)`,
and up to time `t` the process is stopped at `stop t = hittingBtwn m (Set.Iic ε) 0 t`, the first
time in `[0, t]` that the mass is at most `ε > 0` (stopping at time `0` at once if `m_0 ≤ ε`, and
returning `t` if the mass stays above `ε` throughout `[0, t]`): for every `C²` test function `φ`
of compact support,

1. `N_t = Y_{stop t}(φ) - Y_0(φ) - ∫₀^{stop t} Y_s(Δφ / 2) ds` is a `G`-martingale;
2. `N_t ^ 2 - ∫₀^{stop t} (γ / m_s) * (Y_s(φ ^ 2) - Y_s(φ) ^ 2) ds` is a `G`-martingale. -/
theorem_wanted perkins_disintegration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (γ : ℝ) (μ₀ : Measure (Fin d → ℝ))
    (X : ℝ≥0 → Ω → Measure (Fin d → ℝ)) (hX : IsSuperBrownian P γ μ₀ X)
    (ε : ℝ) (hε : 0 < ε) (φ : (Fin d → ℝ) → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    let m : ℝ≥0 → Ω → ℝ := fun t ω => (X t ω).real Set.univ
    let stop : ℝ≥0 → Ω → ℝ≥0 := fun t ω => MeasureTheory.hittingBtwn m (Set.Iic ε) 0 t ω
    let Y : ((Fin d → ℝ) → ℝ) → ℝ≥0 → Ω → ℝ := fun f t ω => (∫ x, f x ∂(X t ω)) / m t ω
    let G : ℝ≥0 → MeasurableSpace Ω := fun t =>
      MeasurableSpace.comap (fun ω (s : ℝ≥0) => m s ω) inferInstance ⊔ processSigma X t
    let N : ℝ≥0 → Ω → ℝ := fun t ω =>
      Y φ (stop t ω) ω - Y φ 0 ω -
        ∫ s in (0 : ℝ)..((stop t ω : ℝ≥0) : ℝ), Y (fun x => coordLaplacian φ x / 2) s.toNNReal ω
    IsMartingaleWrt P G N ∧
    IsMartingaleWrt P G fun t ω => N t ω ^ 2 -
      ∫ s in (0 : ℝ)..((stop t ω : ℝ≥0) : ℝ), γ / m s.toNNReal ω *
        (Y (fun x => φ x ^ 2) s.toNNReal ω - Y φ s.toNNReal ω ^ 2)

/-- **Compact range and Hausdorff dimension of the support of super-Brownian motion** (compact
range: Iscoe 1988; dimension: Dawson and Hochberg 1979, Perkins 1989). Let `X` be a
super-Brownian motion on `ℝ^d` with branching rate `γ > 0` started from a finite measure `μ₀` of
compact support. Then:

1. (Compact range) almost surely the closed range `closure (⋃ t, supp X_t)` is compact; in
   particular every `supp X_t` is compact, although Brownian motion spreads mass everywhere;
2. (Dimension `2`) if `d ≥ 2`, then for every fixed `t > 0`, almost surely on `{X_t ≠ 0}` the
   closed support of `X_t` has Hausdorff dimension `2`. -/
theorem_wanted superBrownian_compact_range_dimH_support {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} (γ : ℝ) (hγ : 0 < γ) (μ₀ : Measure (Fin d → ℝ))
    (hμ₀ : IsCompact μ₀.support)
    (X : ℝ≥0 → Ω → Measure (Fin d → ℝ)) (hX : IsSuperBrownian P γ μ₀ X) :
    (∀ᵐ ω ∂P, IsCompact (closure (⋃ t : ℝ≥0, (X t ω).support))) ∧
    (2 ≤ d → ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P, X t ω ≠ 0 → dimH (X t ω).support = 2)

/-! ## Bertoin–Le Gall flows of bridges -/

/-- A bridge `B` on `[0, 1]`, represented by a global nondecreasing right-continuous extension
`B : ℝ → ℝ` with `B 0 = 0` and `B 1 = 1` (hence mapping `[0, 1]` into `[0, 1]`). -/
def IsBridge (B : ℝ → ℝ) : Prop :=
  Monotone B ∧ (∀ u, ContinuousWithinAt B (Set.Ici u) u) ∧ B 0 = 0 ∧ B 1 = 1

/-- The right-continuous inverse `B⁻¹(v) = inf ({1} ∪ {u ∈ [0, 1] | v < B u})` of a bridge,
clamped to `1` when `{u ∈ [0, 1] | v < B u}` is empty (in particular `B⁻¹(1) = 1`). Two
interior levels `v, v' ∈ (0, 1)` have the same image exactly when they lie in the same jump of
`B` (up to the endpoints of the jumps). -/
noncomputable def bridgeInv (B : ℝ → ℝ) (v : ℝ) : ℝ :=
  sInf (insert (1 : ℝ) {u ∈ Set.Icc (0 : ℝ) 1 | v < B u})

/-- The integral `∫ f dB = ∫₀¹ f (B⁻¹ v) dv` of `f` against the probability measure on `[0, 1]`
whose distribution function is the bridge `B`. -/
noncomputable def bridgeIntegral (B : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, f (bridgeInv B v)

/-- The `Λ`-Fleming–Viot generator applied to the moment function
`ρ ↦ ∏ i, ∫ φ i dρ`, at the measure `ρ = dB`: the sum over sets `J` of at least two of the `n`
factors of Pitman's rate `λ_{n, #J}` (`LambdaCoalescent.mergerRate`) times
`(∫ ∏_{j ∈ J} φ j dρ) * ∏_{i ∉ J} ∫ φ i dρ - ∏ i, ∫ φ i dρ`. -/
noncomputable def lambdaFVGenerator (Λ : Measure unitInterval) [IsFiniteMeasure Λ] {n : ℕ}
    (φ : Fin n → ℝ → ℝ) (B : ℝ → ℝ) : ℝ :=
  ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => 2 ≤ J.card),
    LambdaCoalescent.mergerRate Λ n J.card *
      (bridgeIntegral B (fun r => ∏ j ∈ J, φ j r) * ∏ i ∈ Jᶜ, bridgeIntegral B (φ i) -
        ∏ i, bridgeIntegral B (φ i))

/-- A flow of bridges `(F s t)_{s ≤ t}`, where `F s t ω u` is the fraction of the population at
time `t` descending from the fraction `[0, u]` of the population at time `s`:

* every `F s t ω` is a bridge, `F s t` is measurable, and `F s s` is the identity;
* (exchangeable increments) for every `n`, the increments `F s t ((k + 1) / n) - F s t (k / n)`,
  `k < n`, are exchangeable;
* (cocycle) `F r t = F s t ∘ F r s` on `[0, 1]` almost surely for `r ≤ s ≤ t`;
* (stationary independent increments) the law of `F s t` depends only on `t - s`, and
  `F t₀ t₁, …, F t_{k-1} t_k` are independent for `t₀ ≤ ⋯ ≤ t_k`;
* (continuity) `F 0 t u → u` in probability as `t → 0⁺`. -/
def IsBridgeFlow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : ℝ → ℝ → Ω → ℝ → ℝ) :
    Prop :=
  (∀ s t, s ≤ t → ∀ ω, IsBridge (F s t ω)) ∧
  (∀ s t, s ≤ t → Measurable (F s t)) ∧
  (∀ s ω u, F s s ω u = u) ∧
  (∀ s t, s ≤ t → ∀ (n : ℕ) (π : Equiv.Perm (Fin n)),
    IdentDistrib
      (fun ω (k : Fin n) => F s t ω (((k : ℕ) + 1 : ℝ) / n) - F s t ω (((k : ℕ) : ℝ) / n))
      (fun ω (k : Fin n) => F s t ω (((π k : ℕ) + 1 : ℝ) / n) - F s t ω (((π k : ℕ) : ℝ) / n))
      P P) ∧
  (∀ r s t, r ≤ s → s ≤ t →
    ∀ᵐ ω ∂P, ∀ u ∈ Set.Icc (0 : ℝ) 1, F r t ω u = F s t ω (F r s ω u)) ∧
  (∀ s t h, s ≤ t → IdentDistrib (F s t) (F (s + h) (t + h)) P P) ∧
  (∀ (k : ℕ) (t : Fin (k + 1) → ℝ), Monotone t →
    iIndepFun (fun i : Fin k => F (t i.castSucc) (t i.succ)) P) ∧
  ∀ u ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P (fun t ω => F 0 t ω u) (𝓝[>] 0) (fun _ => u)

/-- **Bertoin–Le Gall flows of bridges and `Λ`-coalescent duality** (Bertoin and Le Gall 2003).
For every finite measure `Λ` on `[0, 1]` there are a probability space, a flow of bridges `F`
(`IsBridgeFlow`), and i.i.d. uniform variables `U i` on `[0, 1]` independent of `F`, such that:

1. (Backward: the `Λ`-coalescent) the ancestor at time `-t` of the present individual `U i` is
   `(F (-t) 0)⁻¹ (U i)` (`bridgeInv`), and for every `n` the partition of `{0, …, n - 1}` into
   classes of equal ancestors, as `t ≥ 0` grows, has the finite-dimensional distributions
   `LambdaPartitionCoalescent.lambdaFDD Λ n` of the `Λ`-coalescent started from singletons;
2. (Forward: the `Λ`-Fleming–Viot process) with `ρ_t = d(F 0 t)` the type distribution at time
   `t` (types being labels in `[0, 1]` of the time-`0` population), for every `n` and continuous
   `φ i`, `∏ i, ∫ φ i dρ_t - ∫₀ᵗ lambdaFVGenerator Λ φ (F 0 s) ds` is a martingale for the
   natural filtration of `(F 0 t)_{t ≥ 0}`; these moment martingales characterize the
   `Λ`-Fleming–Viot process, dual to the `Λ`-coalescent. -/
theorem_wanted bertoin_leGall_bridge_flow_duality (Λ : Measure unitInterval)
    [IsFiniteMeasure Λ] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (F : ℝ → ℝ → Ω → ℝ → ℝ)
      (U : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsBridgeFlow P F ∧
      iIndepFun U P ∧ (∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) ∧
      IndepFun (fun ω i => U i ω) (fun ω (p : ℝ × ℝ) => F p.1 p.2 ω) P ∧
      (∀ (n k : ℕ) (t : Fin (k + 1) → ℝ) (x : Fin (k + 1) → PartitionCoalescent.SamplePartition n),
        0 ≤ t 0 → Monotone t →
        P.real {ω | ∀ (i : Fin (k + 1)) (a b : Fin n), (x i).part a = (x i).part b ↔
            bridgeInv (F (-t i) 0 ω) (U a ω) = bridgeInv (F (-t i) 0 ω) (U b ω)} =
          LambdaPartitionCoalescent.lambdaFDD Λ n t x) ∧
      ∀ (n : ℕ) (φ : Fin n → ℝ → ℝ), (∀ i, Continuous (φ i)) →
        IsMartingaleWrt P (processSigma fun (s : ℝ≥0) ω => F 0 s ω) fun t ω =>
          ∏ i, bridgeIntegral (F 0 t ω) (φ i) -
            ∫ s in (0 : ℝ)..(t : ℝ), lambdaFVGenerator Λ φ (F 0 s ω)

/-! ## Mueller–Mytnik–Quastel noisy Fisher–KPP front speed -/

/-- The process `⟨u_t, φ⟩ - ⟨u_0, φ⟩ - ∫₀ᵗ (⟨u_s, φ''⟩ + ⟨u_s (1 - u_s), φ⟩) ds` of the
martingale problem of the stochastic Fisher–KPP equation, `⟨v, φ⟩ = ∫ v φ dx`. -/
noncomputable def noisyKPPMart {Ω : Type*} (u : ℝ≥0 → ℝ → Ω → ℝ) (φ : ℝ → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  (∫ x, u t x ω * φ x) - (∫ x, u 0 x ω * φ x) -
    ∫ s in (0 : ℝ)..(t : ℝ), ∫ x, (u s.toNNReal x ω * deriv (deriv φ) x +
      u s.toNNReal x ω * (1 - u s.toNNReal x ω) * φ x)

/-- `u` is a weak solution, started from `u_0 = 𝟙_{(-∞, 0]}`, of the stochastic Fisher–KPP
equation with Wright–Fisher noise
`∂ₜu = ∂ₓ²u + u (1 - u) + ε √(u (1 - u)) Ẇ` (`Ẇ` space-time white noise), in the sense of its
martingale problem: `u` takes values in `[0, 1]`, is continuous on `(0, ∞) × ℝ`, has weakly
continuous paths and a finite right interface `sup {x | u_t(x) > 0}`, and for every `C²` test
function `φ` of compact support both `M_t(φ) = noisyKPPMart u φ t` and
`M_t(φ) ^ 2 - ε ^ 2 * ∫₀ᵗ ⟨u_s (1 - u_s), φ ^ 2⟩ ds` are martingales for the natural filtration
of `u`. -/
def IsNoisyKPPSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : ℝ)
    (u : ℝ≥0 → ℝ → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ t x, Measurable (u t x)) ∧
  (∀ t x ω, u t x ω ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x ω, u 0 x ω = if x ≤ 0 then 1 else 0) ∧
  (∀ ω, ContinuousOn (fun p : ℝ≥0 × ℝ => u p.1 p.2 ω) (Set.Ioi 0 ×ˢ Set.univ)) ∧
  (∀ ω (φ : ℝ → ℝ), Continuous φ → HasCompactSupport φ →
    Continuous fun t : ℝ≥0 => ∫ x, u t x ω * φ x) ∧
  (∀ t ω, BddAbove {x | 0 < u t x ω}) ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    IsMartingaleWrt P (processSigma fun t ω x => u t x ω) (noisyKPPMart u φ) ∧
    IsMartingaleWrt P (processSigma fun t ω x => u t x ω) fun t ω =>
      noisyKPPMart u φ t ω ^ 2 - ε ^ 2 *
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ x, u s.toNNReal x ω * (1 - u s.toNNReal x ω) * φ x ^ 2

/-- The right front `R(u_t) = sup {x | u_t(x) > 0}` of a solution (`0` if `u_t` vanishes). -/
noncomputable def noisyKPPFront {Ω : Type*} (u : ℝ≥0 → ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sSup {x | 0 < u t x ω}

/-- **Front speed of the noisy Fisher–KPP equation** (conjectured by Brunet and Derrida 1997;
proved by Mueller, Mytnik and Quastel 2011). There are `ε₀ > 0` and speeds `v ε` such that, for
`0 < ε < ε₀`:

1. a solution of the stochastic Fisher–KPP equation
   `∂ₜu = ∂ₓ²u + u (1 - u) + ε √(u (1 - u)) Ẇ` from `𝟙_{(-∞, 0]}` exists
   (`IsNoisyKPPSolution`);
2. every such solution has asymptotic front speed `v ε`: almost surely `R(u_t) / t → v ε`;

and the speed is below the deterministic speed `2` by the Brunet–Derrida correction:
3. `(2 - v ε) * (log ε⁻²) ^ 2 → π ^ 2` as `ε → 0⁺`, that is,
   `v ε = 2 - π ^ 2 / (log ε⁻²) ^ 2 + o((log ε⁻²)⁻²)`. -/
theorem_wanted mueller_mytnik_quastel_front_speed :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ v : ℝ → ℝ,
      (∀ ε, 0 < ε → ε < ε₀ → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (u : ℝ≥0 → ℝ → Ω → ℝ), IsNoisyKPPSolution P ε u) ∧
      (∀ ε, 0 < ε → ε < ε₀ → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
        (u : ℝ≥0 → ℝ → Ω → ℝ), IsNoisyKPPSolution P ε u →
          ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => noisyKPPFront u t ω / (t : ℝ)) atTop
            (𝓝 (v ε))) ∧
      Tendsto (fun ε => (2 - v ε) * Real.log (1 / ε ^ 2) ^ 2) (𝓝[>] 0) (𝓝 (Real.pi ^ 2))

/-! ## Sawyer's stepping-stone clustering dichotomy -/

/-- The allelic type of gene `i : Fin N` at site `x ∈ ℤ^d` in generation `t` of the neutral
stepping-stone model: generation `0` has types `η₀`, and gene `(x, i)` of generation `t + 1`
copies the type of its parent, gene `J t x i ω` at site `x + D t x i ω` of generation `t`. -/
def steppingStoneType {Ω : Type*} {d N : ℕ} (η₀ : (Fin d → ℤ) → Fin N → Ω → Bool)
    (D : ℕ → (Fin d → ℤ) → Fin N → Ω → Fin d → ℤ) (J : ℕ → (Fin d → ℤ) → Fin N → Ω → Fin N) :
    ℕ → (Fin d → ℤ) → Fin N → Ω → Bool
  | 0, x, i, ω => η₀ x i ω
  | t + 1, x, i, ω => steppingStoneType η₀ D J t (x + D t x i ω) (J t x i ω) ω

/-- **Sawyer's stepping-stone clustering dichotomy** (Sawyer 1976). In the neutral
stepping-stone model on `ℤ^d` with `N` genes per site, each gene of each generation picks its
parent independently: a migration displacement with law `μ` (finite range, positive
probability `μ {0}` of staying, support generating `ℤ^d`) and a uniformly chosen gene at the
target site. The initial types are i.i.d. with `P (type = true) = p`, independent of the
parental choices. Write `H_t = P (type of (x, i) ≠ type of (y, j))` in generation `t`. Then:

1. (Clustering in `d ≤ 2`) `H_t → 0` for all genes `(x, i)` and `(y, j)`;
2. (Coexistence in `d ≥ 3`) if `0 < p < 1`, then for distinct genes `H_t` converges to a positive
   limit.

By duality, for two initially distinct genes,
`H_t = 2 p (1 - p) P (the two ancestral lineages have not coalesced by time t)`, and the
lineages coalesce almost surely iff the difference walk is recurrent, that is, iff `d ≤ 2`. -/
theorem_wanted sawyer_stepping_stone_dichotomy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d N : ℕ} (μ : Measure (Fin d → ℤ)) [IsProbabilityMeasure μ]
    (hfin : ∃ S : Finset (Fin d → ℤ), μ ((S : Set (Fin d → ℤ))ᶜ) = 0) (hstay : 0 < μ {0})
    (hirr : AddSubgroup.closure {z : Fin d → ℤ | 0 < μ {z}} = ⊤) (p : ℝ)
    (η₀ : (Fin d → ℤ) → Fin N → Ω → Bool) (D : ℕ → (Fin d → ℤ) → Fin N → Ω → Fin d → ℤ)
    (J : ℕ → (Fin d → ℤ) → Fin N → Ω → Fin N)
    (hD : iIndepFun (fun q : ℕ × (Fin d → ℤ) × Fin N => D q.1 q.2.1 q.2.2) P ∧
      ∀ t x i, HasLaw (D t x i) μ P)
    (hJ : iIndepFun (fun q : ℕ × (Fin d → ℤ) × Fin N => J q.1 q.2.1 q.2.2) P ∧
      ∀ t x i, HasLaw (J t x i) (uniformOn Set.univ) P)
    (hη : (∀ x i, Measurable (η₀ x i)) ∧
      iIndepFun (fun q : (Fin d → ℤ) × Fin N => η₀ q.1 q.2) P ∧
      ∀ x i, P.real {ω | η₀ x i ω = true} = p)
    (hindep : IndepFun (fun ω (q : ℕ × (Fin d → ℤ) × Fin N) => D q.1 q.2.1 q.2.2 ω)
        (fun ω (q : ℕ × (Fin d → ℤ) × Fin N) => J q.1 q.2.1 q.2.2 ω) P ∧
      IndepFun (fun ω (q : (Fin d → ℤ) × Fin N) => η₀ q.1 q.2 ω)
        (fun ω => ((fun q : ℕ × (Fin d → ℤ) × Fin N => D q.1 q.2.1 q.2.2 ω),
          (fun q : ℕ × (Fin d → ℤ) × Fin N => J q.1 q.2.1 q.2.2 ω))) P) :
    (d ≤ 2 → ∀ (x y : Fin d → ℤ) (i j : Fin N), Tendsto (fun t : ℕ =>
      P.real {ω | steppingStoneType η₀ D J t x i ω ≠ steppingStoneType η₀ D J t y j ω})
        atTop (𝓝 0)) ∧
    (3 ≤ d → 0 < p → p < 1 → ∀ (x y : Fin d → ℤ) (i j : Fin N), (x, i) ≠ (y, j) →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun t : ℕ =>
        P.real {ω | steppingStoneType η₀ D J t x i ω ≠ steppingStoneType η₀ D J t y j ω})
          atTop (𝓝 c))

end WantedExt.Biology.SpatialGenealogiesSuperprocessesWanted
