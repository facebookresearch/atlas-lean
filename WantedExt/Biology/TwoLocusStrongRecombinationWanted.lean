/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Linkage
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.Holder

/-! # Two-locus clines under strong recombination -/

@[expose] public section

namespace WantedExt.Biology.TwoLocusStrongRecombinationWanted

open Filter MeasureTheory Set Topology
open MathlibExt.Biology.PopulationGenetics.Linkage
open scoped NNReal ContDiff

/-- The spatial Euclidean space; the theorem permits every positive dimension. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Four gamete frequencies, with `true` denoting `A` or `B`. -/
abbrev State (n : ℕ) := Space n → Bool × Bool → ℝ

/-- A local smooth defining function, negative on the habitat side of its boundary. -/
def IsBoundaryChart {n : ℕ} (Ω U : Set (Space n)) (φ : Space n → ℝ)
    (x : Space n) : Prop :=
  IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ φ U ∧ φ x = 0 ∧
    gradient φ x ≠ 0 ∧ Ω ∩ U = {y | y ∈ U ∧ φ y < 0}

/-- A bounded, nonempty, connected open habitat with smooth boundary. -/
def IsSmoothDomain {n : ℕ} (Ω : Set (Space n)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ IsConnected Ω ∧
    ∀ x ∈ frontier Ω, ∃ U φ, IsBoundaryChart Ω U φ x

/-- Homogeneous Neumann data, expressed using the outward directions of local charts. -/
def Neumann {n : ℕ} (Ω : Set (Space n)) (f : Space n → ℝ) : Prop :=
  ∀ x ∈ frontier Ω, ∀ U φ, IsBoundaryChart Ω U φ x →
    fderivWithin ℝ f (closure Ω) x (gradient φ x) = 0

/-- The two allele frequencies and linkage disequilibrium of a gamete state. For normalized
states, the third component is also `q_AB - p_A * p_B`. -/
noncomputable def fields {n : ℕ} (q : State n) : Fin 3 → Space n → ℝ :=
  ![fun x => alleleFreqFst (q x) true,
    fun x => alleleFreqSnd (q x) true,
    fun x => linkageDiseq (q x)]

/-- Nonnegative, normalized gamete frequencies on the habitat closure. -/
def Admissible {n : ℕ} (Ω : Set (Space n)) (q : State n) : Prop :=
  ∀ x ∈ closure Ω, (∀ g, 0 ≤ q x g) ∧ ∑ g, q x g = 1

/-- The continuous phase space of the Neumann reaction-diffusion problem. -/
def InPhaseSpace {n : ℕ} (Ω : Set (Space n)) (q : State n) : Prop :=
  Admissible Ω q ∧ ∀ g, ContinuousOn (fun x => q x g) (closure Ω)

/-- Neither allele is absent everywhere at either locus. -/
def NeitherLocusFixed {n : ℕ} (Ω : Set (Space n)) (q : State n) : Prop :=
  ∀ i : Fin 2,
    (∃ x ∈ closure Ω, 0 < fields q i.castSucc x) ∧
    (∃ x ∈ closure Ω, fields q i.castSucc x < 1)

/-- Every gamete is present at every point, including the boundary. -/
def Internal {n : ℕ} (Ω : Set (Space n)) (q : State n) : Prop :=
  ∀ x ∈ closure Ω, ∀ g, 0 < q x g

/-- At least one locus is identically fixed for one of its alleles. -/
def HasFixedLocus {n : ℕ} (Ω : Set (Space n)) (q : State n) : Prop :=
  ∃ i : Fin 2, EqOn (fields q i.castSucc) 0 (closure Ω) ∨
    EqOn (fields q i.castSucc) 1 (closure Ω)

/-- Sum of suprema of the operator norms of derivatives of orders zero through `k`.
On `Cᵏ` fields on the compact closure this is a standard `Cᵏ` norm. -/
noncomputable def cNorm {n : ℕ} (Ω : Set (Space n)) (k : ℕ)
    (f : Space n → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    sSup ((fun x => ‖iteratedFDerivWithin ℝ j f (closure Ω) x‖) '' closure Ω)

/-- Product `Cᵏ` distance for the three fields `(p_A, p_B, D)`. -/
noncomputable def fieldDistance {n : ℕ} (Ω : Set (Space n)) (k : ℕ)
    (q r : State n) : ℝ :=
  ∑ i : Fin 3, cNorm Ω k (fun x => fields q i x - fields r i x)

/-- Diffusion one, selection strength `lam`, and recombination rate `ε⁻¹`. -/
noncomputable def rhs {n : ℕ} (Ω : Set (Space n)) (α β : Space n → ℝ)
    (lam ε : ℝ) (q : State n) : Fin 3 → Space n → ℝ :=
  let p := fields q 0
  let r := fields q 1
  let d := fields q 2
  ![fun x => InnerProductSpace.laplacianWithin p Ω x +
      lam * α x * p x * (1 - p x) + lam * β x * d x,
    fun x => InnerProductSpace.laplacianWithin r Ω x +
      lam * β x * r x * (1 - r x) + lam * α x * d x,
    fun x => InnerProductSpace.laplacianWithin d Ω x +
      2 * inner ℝ (gradientWithin p Ω x) (gradientWithin r Ω x) +
      lam * (α x * (1 - 2 * p x) + β x * (1 - 2 * r x)) * d x - ε⁻¹ * d x]

/-- A classical, admissible equilibrium of the three-field Neumann system. -/
def IsEquilibrium {n : ℕ} (Ω : Set (Space n)) (α β : Space n → ℝ)
    (lam ε : ℝ) (q : State n) : Prop :=
  Admissible Ω q ∧
    (∀ g, ContDiffOn ℝ 2 (fun x => q x g) (closure Ω)) ∧
    (∀ i, Neumann Ω (fields q i)) ∧ ∀ x ∈ Ω, ∀ i, rhs Ω α β lam ε q i x = 0

/-- A global classical solution for positive times with continuous initial gamete data.
Only restrictions to the habitat closure are constrained. -/
def IsTrajectory {n : ℕ} (Ω : Set (Space n)) (α β : Space n → ℝ)
    (lam ε : ℝ) (u : ℝ → State n) : Prop :=
  (∀ g, ContinuousOn (fun tx : ℝ × Space n => u tx.1 tx.2 g)
    (Ici 0 ×ˢ closure Ω)) ∧
  (∀ t, 0 ≤ t → Admissible Ω (u t)) ∧
  ∀ t, 0 < t →
    (∀ g, ContDiffOn ℝ 2 (fun x => u t x g) (closure Ω)) ∧
    (∀ i, Neumann Ω (fields (u t) i)) ∧
    ∀ x ∈ Ω, ∀ i,
      HasDerivAt (fun s => fields (u s) i x) (rhs Ω α β lam ε (u t) i x) t

/-- Global attraction from all continuous admissible data with neither locus fixed,
including existence of a trajectory from each such datum, and convergence in `C²`. -/
def GloballyAttracts {n : ℕ} (Ω : Set (Space n)) (α β : Space n → ℝ)
    (lam ε : ℝ) (q : State n) : Prop :=
  (∀ q₀, InPhaseSpace Ω q₀ → NeitherLocusFixed Ω q₀ →
    ∃ u, IsTrajectory Ω α β lam ε u ∧ EqOn (u 0) q₀ (closure Ω)) ∧
  ∀ u, IsTrajectory Ω α β lam ε u → NeitherLocusFixed Ω (u 0) →
    Tendsto (fun t => fieldDistance Ω 2 (u t) q) atTop (𝓝 0)

/-- Lyapunov stability in the continuous phase space, for every admissible trajectory. -/
def Stable {n : ℕ} (Ω : Set (Space n)) (α β : Space n → ℝ)
    (lam ε : ℝ) (q : State n) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ u, IsTrajectory Ω α β lam ε u → fieldDistance Ω 0 (u 0) q < δ →
      ∀ t, 0 ≤ t → fieldDistance Ω 0 (u t) q < η

/-- Global asymptotic stability relative to data with neither locus fixed. -/
def GloballyAsymptoticallyStable {n : ℕ} (Ω : Set (Space n)) (α β : Space n → ℝ)
    (lam ε : ℝ) (q : State n) : Prop :=
  GloballyAttracts Ω α β lam ε q ∧ Stable Ω α β lam ε q

/-- Uniqueness among internal equilibria, with equality on the habitat closure. -/
def UniqueInternal {n : ℕ} (Ω : Set (Space n)) (α β : Space n → ℝ)
    (lam ε : ℝ) (q : State n) : Prop :=
  ∀ r, IsEquilibrium Ω α β lam ε r → Internal Ω r → EqOn r q (closure Ω)

/-- The stationary one-locus logistic Neumann equation. -/
def IsOneLocusEquilibrium {n : ℕ} (Ω : Set (Space n)) (h : Space n → ℝ)
    (lam : ℝ) (θ : Space n → ℝ) : Prop :=
  ContDiffOn ℝ 2 θ (closure Ω) ∧ Neumann Ω θ ∧
    (∀ x ∈ closure Ω, 0 ≤ θ x ∧ θ x ≤ 1) ∧
    ∀ x ∈ Ω,
      InnerProductSpace.laplacianWithin θ Ω x + lam * h x * θ x * (1 - θ x) = 0

/-- A global solution of the one-locus logistic Neumann equation. -/
def IsOneLocusTrajectory {n : ℕ} (Ω : Set (Space n)) (h : Space n → ℝ)
    (lam : ℝ) (v : ℝ → Space n → ℝ) : Prop :=
  ContinuousOn (fun tx : ℝ × Space n => v tx.1 tx.2) (Ici 0 ×ˢ closure Ω) ∧
    (∀ t, 0 ≤ t → ∀ x ∈ closure Ω, 0 ≤ v t x ∧ v t x ≤ 1) ∧
    ∀ t, 0 < t → ContDiffOn ℝ 2 (v t) (closure Ω) ∧ Neumann Ω (v t) ∧
      ∀ x ∈ Ω, HasDerivAt (fun s => v s x)
        (InnerProductSpace.laplacianWithin (v t) Ω x +
          lam * h x * v t x * (1 - v t x)) t

/-- The reference `θ_h` attracts all nonfixed continuous data, each of which admits a
global one-locus trajectory. -/
def IsOneLocusReference {n : ℕ} (Ω : Set (Space n)) (h : Space n → ℝ)
    (lam : ℝ) (θ : Space n → ℝ) : Prop :=
  IsOneLocusEquilibrium Ω h lam θ ∧
    (∀ v₀ : Space n → ℝ, ContinuousOn v₀ (closure Ω) →
      (∀ x ∈ closure Ω, 0 ≤ v₀ x ∧ v₀ x ≤ 1) →
      (∃ x ∈ closure Ω, 0 < v₀ x) → (∃ x ∈ closure Ω, v₀ x < 1) →
      ∃ v, IsOneLocusTrajectory Ω h lam v ∧ EqOn (v 0) v₀ (closure Ω)) ∧
    ∀ v, IsOneLocusTrajectory Ω h lam v →
      (∃ x ∈ closure Ω, 0 < v 0 x) → (∃ x ∈ closure Ω, v 0 x < 1) →
      Tendsto (fun t => cNorm Ω 0 (fun x => v t x - θ x)) atTop (𝓝 0)

/-- A nonconstant one-locus cline with both alleles present. -/
def IsCline {n : ℕ} (Ω : Set (Space n)) (θ : Space n → ℝ) : Prop :=
  (∀ x ∈ closure Ω, 0 < θ x ∧ θ x < 1) ∧
    ∃ x ∈ Ω, ∃ y ∈ Ω, θ x ≠ θ y

/-- Existence of a one-locus logistic Neumann cline. -/
def OneLocusClineExists {n : ℕ} (Ω : Set (Space n)) (h : Space n → ℝ)
    (lam : ℝ) : Prop :=
  ∃ θ, IsOneLocusEquilibrium Ω h lam θ ∧ IsCline Ω θ

/-- Spatial mean with respect to Euclidean Lebesgue measure. -/
noncomputable def spatialMean {n : ℕ} (Ω : Set (Space n)) (h : Space n → ℝ) : ℝ :=
  (∫ x in Ω, h x) / volume.real Ω

/-- The positive parameter admitting a strictly positive Neumann eigenfunction. -/
def IsPositiveNeumannEigenvalue {n : ℕ} (Ω : Set (Space n))
    (h : Space n → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ ∃ φ, ContDiffOn ℝ 2 φ (closure Ω) ∧ Neumann Ω φ ∧
    (∀ x ∈ closure Ω, 0 < φ x) ∧
    ∀ x ∈ Ω, InnerProductSpace.laplacianWithin φ Ω x + μ * h x * φ x = 0

/-- The mean-dependent threshold; zero mean has threshold zero. -/
def IsOneLocusThreshold {n : ℕ} (Ω : Set (Space n)) (h : Space n → ℝ)
    (μ : ℝ) : Prop :=
  0 ≤ μ ∧
    (spatialMean Ω h < 0 → IsPositiveNeumannEigenvalue Ω h μ) ∧
    (0 < spatialMean Ω h → IsPositiveNeumannEigenvalue Ω (fun x => -h x) μ) ∧
    (spatialMean Ω h = 0 → μ = 0)

/-- Product of the one-locus equilibria in linkage equilibrium. -/
def productState {n : ℕ} (θA θB : Space n → ℝ) : State n :=
  fun x g => (if g.1 then θA x else 1 - θA x) *
    (if g.2 then θB x else 1 - θB x)

/-- Two-locus clines under strong recombination. On a bounded smooth connected habitat in
any positive dimension, sign-changing Hölder selection coefficients and a fixed positive
selection strength away from the maximum one-locus threshold give, for all sufficiently
small positive `ε`, a common equilibrium attracting every admissible nonfixed trajectory
in `C²`. Below the maximum threshold there is no internal equilibrium and the attractor is
exactly the product of the one-locus references, with a locus fixed. Above it the attractor
has all four gametes present, is unique among internal equilibria and globally
asymptotically stable, and its allele-frequency `C¹` error plus disequilibrium `C⁰` norm is
bounded by `C * ε`, with `C` independent of `ε`. An internal, unique, globally asymptotically
stable equilibrium exists exactly when both one-locus clines exist.

The nonempty connected open habitat and continuous normalized initial gamete data are
the domain and phase-space conventions of the reaction-diffusion model. Boundary
regularity uses local smooth defining functions, without global smooth extensions.
Stability is in the continuous phase space; attraction is in `C²`. Equality concerns the
habitat closure. Zero spatial means are retained by allowing zero one-locus thresholds.

Source: L. Su, K.-Y. Lam and R. Bürger, "Two-locus clines maintained by diffusion and
recombination in a heterogeneous environment", J. Differential Equations 266 (2019),
7909–7947, https://doi.org/10.1016/j.jde.2018.12.022; preprint arXiv:1808.03665,
https://doi.org/10.48550/arXiv.1808.03665, Theorem 7.1, Section 2 and Theorem 3.4. -/
theorem_wanted two_locus_cline_under_strong_recombination
    {n : ℕ} (hn : 0 < n) (Ω : Set (Space n)) (hΩ : IsSmoothDomain Ω)
    (α β : Space n → ℝ) (γ : ℝ≥0) (hγ : 0 < γ ∧ γ ≤ 1)
    (hα : ∃ K : ℝ≥0, HolderOnWith K γ α (closure Ω))
    (hβ : ∃ K : ℝ≥0, HolderOnWith K γ β (closure Ω))
    (hαsign : (∃ x ∈ Ω, α x < 0) ∧ (∃ x ∈ Ω, 0 < α x))
    (hβsign : (∃ x ∈ Ω, β x < 0) ∧ (∃ x ∈ Ω, 0 < β x))
    (lambdaA lambdaB : ℝ) (hlambdaA : IsOneLocusThreshold Ω α lambdaA)
    (hlambdaB : IsOneLocusThreshold Ω β lambdaB)
    (lam : ℝ) (hlam : 0 < lam) (hcritical : lam ≠ max lambdaA lambdaB)
    (θA θB : Space n → ℝ) (hθA : IsOneLocusReference Ω α lam θA)
    (hθB : IsOneLocusReference Ω β lam θB) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∃ qhat : ℝ → State n,
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        IsEquilibrium Ω α β lam ε (qhat ε) ∧
        GloballyAttracts Ω α β lam ε (qhat ε) ∧
        (lam < max lambdaA lambdaB →
          (∀ q, IsEquilibrium Ω α β lam ε q → ¬ Internal Ω q) ∧
          EqOn (qhat ε) (productState θA θB) (closure Ω) ∧
          (∀ x ∈ closure Ω, fields (qhat ε) 2 x = 0) ∧
          HasFixedLocus Ω (qhat ε)) ∧
        (max lambdaA lambdaB < lam →
          Internal Ω (qhat ε) ∧ UniqueInternal Ω α β lam ε (qhat ε) ∧
          GloballyAsymptoticallyStable Ω α β lam ε (qhat ε) ∧
          IsCline Ω θA ∧ IsCline Ω θB ∧
          cNorm Ω 1 (fun x => fields (qhat ε) 0 x - θA x) +
            cNorm Ω 1 (fun x => fields (qhat ε) 1 x - θB x) +
            cNorm Ω 0 (fields (qhat ε) 2) ≤ C * ε) ∧
        ((∃ q, IsEquilibrium Ω α β lam ε q ∧ Internal Ω q ∧
          UniqueInternal Ω α β lam ε q ∧ GloballyAsymptoticallyStable Ω α β lam ε q) ↔
          OneLocusClineExists Ω α lam ∧ OneLocusClineExists Ω β lam)

end WantedExt.Biology.TwoLocusStrongRecombinationWanted
