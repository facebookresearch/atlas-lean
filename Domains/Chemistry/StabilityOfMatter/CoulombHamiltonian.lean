/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Coulomb Hamiltonians of charged quantum particles

Shared interface for the stability-of-matter and molecular-spectra statements. Hartree atomic
units are used throughout (`ħ = m_e = e = 1`): a particle of mass `m` has kinetic energy
`-(1 / (2 m)) Δ`, so an electron has `-(1/2) Δ`.

A wavefunction of `n` particles with `q` spin states each is a function
`ψ σ x` of spin labels `σ : Fin n → Fin q` and positions `x : Fin n → Fin 3 → ℝ`; the Hilbert space
is `L²` for counting measure on spin labels times Lebesgue measure on `ℝ^{3n}`, which is
`L²((ℝ³ × {1, …, q})ⁿ)`. Permutation symmetry acts jointly on positions and spin labels.

The self-adjoint Coulomb Hamiltonian is encoded through its graph: by Kato's theorem the operator
given by the differential expression on smooth compactly supported test functions (of the
prescribed symmetry) is essentially self-adjoint, so the self-adjoint Hamiltonian is its closure.
`InClosureGraph adm act f g` says `(f, g)` lies in the closure of the graph of `act` restricted to
admissible test functions, i.e. `f` is in the domain and `H f = g`; eigenpairs are defined from
it. Spectrum and essential spectrum are defined directly by Weyl approximate-eigenvector
sequences of admissible test functions (an operator core), not from `InClosureGraph`; ground
state energies are infima of the energy over normalized admissible test functions (a form core).
-/

@[expose] public section

namespace Domains.Chemistry.StabilityOfMatter

open MeasureTheory Filter Topology

/-- The Euclidean distance `|u - v|` on `ℝ³`, in coordinates. -/
noncomputable def euclidDist (u v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ a : Fin 3, (u a - v a) ^ 2)

/-- Configurations `x = (x₁, …, xₙ) ∈ (ℝ³)ⁿ` of `n` particles. -/
abbrev Positions (n : ℕ) : Type := Fin n → Fin 3 → ℝ

/-- Spin labels `σ = (σ₁, …, σₙ) ∈ {1, …, q}ⁿ` of `n` particles with `q` spin states. -/
abbrev SpinLabels (n q : ℕ) : Type := Fin n → Fin q

/-- A wavefunction written by spin components, `ψ σ x`. -/
abbrev SpinWaveFn (n q : ℕ) : Type := SpinLabels n q → Positions n → ℂ

/-- Counting measure on spin labels times Lebesgue measure on `ℝ^{3n}`. -/
noncomputable def configMeasure (n q : ℕ) : Measure (SpinLabels n q × Positions n) :=
  (Measure.count : Measure (SpinLabels n q)).prod (volume : Measure (Positions n))

/-- The Hilbert space `L²((ℝ³ × {1, …, q})ⁿ; ℂ)` of `n` particles with `q` spin states. -/
abbrev WaveSpace (n q : ℕ) : Type := Lp ℂ 2 (configMeasure n q)

/-- A spin-component wavefunction as a function on `{1, …, q}ⁿ × (ℝ³)ⁿ`. -/
def onConfig {n q : ℕ} (φ : SpinWaveFn n q) : SpinLabels n q × Positions n → ℂ :=
  fun p => φ p.1 p.2

/-- The coordinate direction `e_{i,a}`: unit vector along axis `a` of particle `i`. -/
def coordDir {n : ℕ} (i : Fin n) (a : Fin 3) : Positions n :=
  fun j b => if j = i ∧ b = a then 1 else 0

/-- Second directional derivative `∂_v² f (x)`. -/
noncomputable def secondPartial {n : ℕ} (f : Positions n → ℂ) (v x : Positions n) : ℂ :=
  fderiv ℝ (fun y => fderiv ℝ f y v) x v

/-- The Laplacian `Δᵢ f (x)` in the coordinates of particle `i`. -/
noncomputable def laplacianAt {n : ℕ} (i : Fin n) (f : Positions n → ℂ) (x : Positions n) : ℂ :=
  ∑ a : Fin 3, secondPartial f (coordDir i a) x

/-- The Coulomb energy `∑_{i<j} eᵢ eⱼ / |yᵢ - yⱼ| + ∑ᵢ ∑ₖ eᵢ Zₖ / |yᵢ - Rₖ| + U` of `n` charges
`e` at `y` and `K` clamped charges `Z` at `R`, plus a constant `U` (Hartree units). Values on
the null coincidence set are irrelevant. -/
noncomputable def coulombPotential {n K : ℕ} (e : Fin n → ℝ) (Z : Fin K → ℝ)
    (R : Fin K → Fin 3 → ℝ) (U : ℝ) (y : Positions n) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, if i < j then e i * e j / euclidDist (y i) (y j) else 0) +
    (∑ i : Fin n, ∑ k : Fin K, e i * Z k / euclidDist (y i) (R k)) + U

/-- The nuclear repulsion `U = ∑_{k<l} Zₖ Zₗ / |Rₖ - Rₗ|`. -/
noncomputable def nuclearRepulsion {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ l : Fin K, if k < l then Z k * Z l / euclidDist (R k) (R l) else 0

/-- The Hamiltonian `∑ᵢ -(1 / (2 mᵢ)) Δᵢ + V` (with `V = coulombPotential e Z R U`) applied to a
wavefunction, spin component by spin component. -/
noncomputable def coulombAction {n q K : ℕ} (m e : Fin n → ℝ) (Z : Fin K → ℝ)
    (R : Fin K → Fin 3 → ℝ) (U : ℝ) (φ : SpinWaveFn n q) : SpinWaveFn n q :=
  fun σ x => (∑ i : Fin n, -((1 / (2 * m i) : ℝ) : ℂ) * laplacianAt i (φ σ) x) +
    (coulombPotential e Z R U x : ℂ) * φ σ x

/-- `N` electrons (mass `1`, charge `-1`) and `K` mobile nuclei of masses `M` and charges `Z`, no
clamped charges: the full molecular Hamiltonian on `N + K` particles (electrons first). -/
noncomputable def moleculeAction {q : ℕ} (N K : ℕ) (M Z : Fin K → ℝ)
    (φ : SpinWaveFn (N + K) q) : SpinWaveFn (N + K) q :=
  coulombAction (Fin.append (fun _ : Fin N => (1 : ℝ)) M) (Fin.append (fun _ : Fin N => (-1 : ℝ)) Z)
    (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → Fin 3 → ℝ) 0 φ

/-- The clamped-nuclei electronic Hamiltonian `∑ᵢ (-(1/2) Δᵢ - ∑ₖ Zₖ / |xᵢ - Rₖ|) +
∑_{i<j} 1 / |xᵢ - xⱼ| + U`, nuclear repulsion `U` included. -/
noncomputable def electronicAction {N q K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ)
    (φ : SpinWaveFn N q) : SpinWaveFn N q :=
  coulombAction (fun _ => 1) (fun _ => -1) Z R (nuclearRepulsion Z R) φ

/-- Smooth (`C^∞`) compactly supported spin components. -/
def IsTestFunction {n q : ℕ} (φ : SpinWaveFn n q) : Prop :=
  ∀ σ : SpinLabels n q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ σ) ∧ HasCompactSupport (φ σ)

/-- Exchange symmetry: exchanging (positions and spins of) two particles of the same species
multiplies `φ` by `-1` for a fermionic species and by `1` for a bosonic one. Particles of
different species are not exchanged. -/
def IsExchangeSymmetric {n q : ℕ} {S : Type} (species : Fin n → S) (fermionic : S → Bool)
    (φ : SpinWaveFn n q) : Prop :=
  ∀ i j : Fin n, i ≠ j → species i = species j → ∀ (σ : SpinLabels n q) (x : Positions n),
    φ (σ ∘ ⇑(Equiv.swap i j)) (x ∘ ⇑(Equiv.swap i j)) =
      (if fermionic (species i) then (-1 : ℂ) else 1) * φ σ x

/-- Statistics of identical particles. -/
inductive ParticleStatistics where
  /-- No symmetry constraint (the full space). -/
  | distinguishable
  /-- Symmetric functions. -/
  | bosonic
  /-- Antisymmetric functions. -/
  | fermionic

/-- The symmetry constraint of a statistics on `n` identical particles. -/
def ParticleStatistics.Admissible {n q : ℕ} : ParticleStatistics → SpinWaveFn n q → Prop
  | .distinguishable, _ => True
  | .bosonic, φ => IsExchangeSymmetric (fun _ : Fin n => ()) (fun _ => false) φ
  | .fermionic, φ => IsExchangeSymmetric (fun _ : Fin n => ()) (fun _ => true) φ

/-- Admissible electronic test functions for a statistics. -/
def electronicAdmissible {n q : ℕ} (stat : ParticleStatistics) (φ : SpinWaveFn n q) : Prop :=
  IsTestFunction φ ∧ stat.Admissible φ

/-- `(f, g)` lies in the `L²` closure of the graph of `act` on admissible test functions: the graph
of the self-adjoint Hamiltonian, so `f` is in its domain and `H f = g`. -/
def InClosureGraph {n q : ℕ} (adm : SpinWaveFn n q → Prop)
    (act : SpinWaveFn n q → SpinWaveFn n q) (f g : WaveSpace n q) : Prop :=
  ∃ φ : ℕ → SpinWaveFn n q, (∀ k, adm (φ k)) ∧
    Tendsto (fun k => eLpNorm (fun p => onConfig (φ k) p - f p) 2 (configMeasure n q))
      atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (fun p => onConfig (act (φ k)) p - g p) 2 (configMeasure n q))
      atTop (𝓝 0)

/-- `f ≠ 0` is an eigenvector with eigenvalue `E`: `H f = E f`. -/
def IsEigenpair {n q : ℕ} (adm : SpinWaveFn n q → Prop)
    (act : SpinWaveFn n q → SpinWaveFn n q) (f : WaveSpace n q) (E : ℝ) : Prop :=
  f ≠ 0 ∧ InClosureGraph adm act f ((E : ℂ) • f)

/-- `E` is in the spectrum, defined by Weyl approximate-eigenvector sequences of test functions:
there are normalized admissible test functions `φₖ` with `‖(H - E) φₖ‖ → 0`. It is defined
directly from `act` on test functions, not from `InClosureGraph`; for self-adjoint `H` the
spectrum is real and equals the approximate point spectrum, and test functions form a core. -/
def InSpectrum {n q : ℕ} (adm : SpinWaveFn n q → Prop)
    (act : SpinWaveFn n q → SpinWaveFn n q) (E : ℝ) : Prop :=
  ∃ φ : ℕ → SpinWaveFn n q, (∀ k, adm (φ k)) ∧
    (∀ k, eLpNorm (onConfig (φ k)) 2 (configMeasure n q) = 1) ∧
    Tendsto (fun k => eLpNorm (fun p => onConfig (act (φ k)) p - (E : ℂ) * onConfig (φ k) p) 2
      (configMeasure n q)) atTop (𝓝 0)

/-- `E` is in the essential spectrum, defined by Weyl's criterion on test functions: a
normalized, weakly null sequence of admissible test functions `φₖ` with `‖(H - E) φₖ‖ → 0`. It
is defined directly from `act` on test functions, not from `InClosureGraph`; test functions
form an operator core of the self-adjoint `H`. -/
def InEssentialSpectrum {n q : ℕ} (adm : SpinWaveFn n q → Prop)
    (act : SpinWaveFn n q → SpinWaveFn n q) (E : ℝ) : Prop :=
  ∃ φ : ℕ → SpinWaveFn n q, (∀ k, adm (φ k)) ∧
    (∀ k, eLpNorm (onConfig (φ k)) 2 (configMeasure n q) = 1) ∧
    (∀ g : WaveSpace n q, Tendsto (fun k =>
      ∫ p, starRingEnd ℂ (g p) * onConfig (φ k) p ∂configMeasure n q) atTop (𝓝 0)) ∧
    Tendsto (fun k => eLpNorm (fun p => onConfig (act (φ k)) p - (E : ℂ) * onConfig (φ k) p) 2
      (configMeasure n q)) atTop (𝓝 0)

/-- The squared norm `‖φ‖² = ∑_σ ∫ |φ σ x|² dx`. -/
noncomputable def normSq {n q : ℕ} (φ : SpinWaveFn n q) : ℝ :=
  ∫ p, ‖onConfig φ p‖ ^ 2 ∂configMeasure n q

/-- The energy `Re ⟨φ, H φ⟩` of a test function. -/
noncomputable def energyExpectation {n q : ℕ} (act : SpinWaveFn n q → SpinWaveFn n q)
    (φ : SpinWaveFn n q) : ℝ :=
  (∫ p, starRingEnd ℂ (onConfig φ p) * onConfig (act φ) p ∂configMeasure n q).re

/-- `E = inf spec H`: the greatest lower bound of the energies of normalized admissible test
functions (a form core). -/
def IsGroundStateEnergy {n q : ℕ} (adm : SpinWaveFn n q → Prop)
    (act : SpinWaveFn n q → SpinWaveFn n q) (E : ℝ) : Prop :=
  IsGLB {e : ℝ | ∃ φ, adm φ ∧ normSq φ = 1 ∧ energyExpectation act φ = e} E

/-- `E = E_N`, the ground state energy of `N` electrons in the field of the clamped nuclei, with
`E_0 = U` the nuclear repulsion. -/
def IsElectronicGroundEnergy (stat : ParticleStatistics) (N q : ℕ) {K : ℕ} (Z : Fin K → ℝ)
    (R : Fin K → Fin 3 → ℝ) (E : ℝ) : Prop :=
  if N = 0 then E = nuclearRepulsion Z R else
    IsGroundStateEnergy (electronicAdmissible (n := N) (q := q) stat) (electronicAction Z R) E

end Domains.Chemistry.StabilityOfMatter
