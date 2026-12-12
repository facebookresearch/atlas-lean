/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Shared definitions for molecular interactions and electronic dynamics

Model definitions shared by the wanted statements on molecular symmetry, interactions and electronic
dynamics: electron configuration spaces, the Coulomb potentials of clamped nuclei, self-adjoint
realizations of Schrödinger differential expressions, antisymmetry under electron exchange, and
the spectrum, eigenspaces, discrete spectrum and essential spectrum of a self-adjoint operator
relative to a subspace.

## Conventions

* Atomic units: `ħ = mₑ = e = 1`, so the kinetic energy of an electron is `-½ Δ`.
* A point of `ℝ³` is `Fin 3 → ℝ`; distances `dist3` and the norm `configNorm` on `ℝ^{3N}` are
  written out as Euclidean square roots (the sup norm of Lean's product type is not used).
* Lebesgue measure on `ℝ^{3N}` is the product measure `volume` on `Fin N → Fin 3 → ℝ`. A spin
  configuration is `Fin N → Fin 2`, with `0` spin up and `1` spin down, carrying counting measure.
* An unbounded operator is a `LinearPMap`; self-adjointness is `IsSelfAdjoint` for the
  `LinearPMap` adjoint. A realization of a differential expression is the self-adjoint operator
  that extends the expression on smooth functions of bounded support and is the closure of that
  restriction (so the expression is essentially self-adjoint there and the realization is unique).
* Coulomb terms `1 / r` take Lean's value `0` at `r = 0`, on a set of measure zero.

## Sources

* B. Simon, *Schrödinger operators in the twentieth century*, Journal of Mathematical Physics 41
  (2000) 3523–3555, https://doi.org/10.1063/1.533321 (the clamped-nuclei Coulomb Hamiltonian,
  Kato self-adjointness, essential spectrum).
* P. D. Hislop and I. M. Sigal, *Introduction to Spectral Theory*, Applied Mathematical Sciences,
  Springer, 1996, https://doi.org/10.1007/978-1-4612-0741-2 (spectrum, discrete and essential
  spectrum of self-adjoint operators).
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.MolecularDynamics

open MeasureTheory

/-! ## Configuration spaces and Coulomb potentials -/

/-- Positions `(x₁, …, x_N)` of `N` electrons in `ℝ³`, i.e. a point of `ℝ^{3N}`. -/
abbrev ElectronConfig (N : ℕ) : Type := Fin N → Fin 3 → ℝ

/-- Spin labels `(s₁, …, s_N)` of `N` electrons; `0` is spin up and `1` is spin down. -/
abbrev SpinConfig (N : ℕ) : Type := Fin N → Fin 2

/-- The Euclidean distance `|u - v| = √(∑ₐ (uₐ - vₐ)²)` of two points of `ℝ³`. -/
def dist3 (u v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ a, (u a - v a) ^ 2)

/-- The Euclidean norm `|x| = √(∑ᵢ ∑ₐ x_{i,a}²)` of a configuration `x ∈ ℝ^{3N}`. -/
def configNorm {N : ℕ} (x : ElectronConfig N) : ℝ :=
  Real.sqrt (∑ i, ∑ a, x i a ^ 2)

/-- Lebesgue measure on `ℝ^{3N}` times counting measure on the spin labels: the measure of
`L²((ℝ³ × {↑, ↓})^N)`, with the position and spin coordinates grouped separately. -/
def spinMeasure (N : ℕ) : Measure (ElectronConfig N × SpinConfig N) :=
  (volume : Measure (ElectronConfig N)).prod Measure.count

/-- The second directional derivative `∂ᵥ² f (x) = D(D f · v)(x) · v`. -/
def secondPartial {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (v x : E) : F :=
  fderiv ℝ (fun y => fderiv ℝ f y v) x v

/-- The unit coordinate vector of `ℝ^{3N}` for coordinate `a` of electron `i`. -/
def electronCoord {N : ℕ} (i : Fin N) (a : Fin 3) : ElectronConfig N :=
  Pi.single i (Pi.single a (1 : ℝ))

/-- The electronic kinetic-energy expression `-½ ∑ᵢ Δ_{xᵢ} f` in atomic units. -/
def kineticTerm {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ElectronConfig N → F) (x : ElectronConfig N) : F :=
  (-(1 / 2 : ℝ)) • ∑ i, ∑ a, secondPartial f (electronCoord i a) x

/-- Electron–nucleus attraction `-∑ᵢ ∑_A Z_A / |xᵢ - R_A|` for nuclei of charges `Z` at `R`. -/
def nuclearAttraction {N K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ)
    (x : ElectronConfig N) : ℝ :=
  -∑ i, ∑ A, Z A / dist3 (x i) (R A)

/-- Electron–electron repulsion `∑_{i < j} 1 / |xᵢ - xⱼ|`. -/
def electronRepulsion {N : ℕ} (x : ElectronConfig N) : ℝ :=
  ∑ i, ∑ j, if i < j then 1 / dist3 (x i) (x j) else 0

/-- Nucleus–nucleus repulsion `∑_{A < B} Z_A Z_B / |R_A - R_B|`. -/
def nuclearRepulsion {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ) : ℝ :=
  ∑ A, ∑ B, if A < B then Z A * Z B / dist3 (R A) (R B) else 0

/-- The clamped-nuclei electronic potential: electron–nucleus attraction plus electron–electron
repulsion (without the nuclear repulsion constant). -/
def electronicPotential {N K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ)
    (x : ElectronConfig N) : ℝ :=
  nuclearAttraction Z R x + electronRepulsion x

/-! ## Self-adjoint realizations -/

/-- `H` is the self-adjoint realization in `L²(μ; F)` of the expression `op` on the set `𝒞` of
test functions: `H` is self-adjoint, every `f ∈ 𝒞` is square integrable, lies in the domain of
`H` and satisfies `H f = op f` almost everywhere, and `H` is the closure of its restriction to
the span of `𝒞`. The last condition says `𝒞` is a core, so such an `H` is unique when it exists.
A self-adjoint operator is closed, so each of its restrictions is closable and
`LinearPMap.closure` here is the genuine closure, never its non-closable fallback. -/
def IsSelfAdjointRealization {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (μ : Measure X) (𝒞 : Set (X → F))
    (op : (X → F) → X → F) (H : Lp F 2 μ →ₗ.[ℂ] Lp F 2 μ) : Prop :=
  IsSelfAdjoint H ∧
    (∀ f ∈ 𝒞, ∃ hf : MemLp f 2 μ, ∃ hd : hf.toLp f ∈ H.domain,
      ⇑(H ⟨hf.toLp f, hd⟩) =ᵐ[μ] op f) ∧
    H = (H.domRestrict
      (Submodule.span ℂ {ψ | ∃ f ∈ 𝒞, ∃ hf : MemLp f 2 μ, ψ = hf.toLp f})).closure

/-- Smooth complex functions on `ℝ^{3N}` that vanish outside a ball. -/
def smoothBoundedSupport (N : ℕ) : Set (ElectronConfig N → ℂ) :=
  {f | (∀ k : ℕ, ContDiff ℝ k f) ∧ ∃ r : ℝ, ∀ x, r < configNorm x → f x = 0}

/-- `H` is the self-adjoint Schrödinger operator `-½ ∑ᵢ Δ_{xᵢ} + V` on `L²(ℝ^{3N})` (spinless
electrons, no symmetry constraint), realized from smooth functions of bounded support. -/
def IsSchrodingerOperator {N : ℕ} (V : ElectronConfig N → ℝ)
    (H : Lp ℂ 2 (volume : Measure (ElectronConfig N)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (ElectronConfig N))) : Prop :=
  IsSelfAdjointRealization volume (smoothBoundedSupport N)
    (fun f x => kineticTerm f x + (V x : ℂ) * f x) H

/-- `H` is the self-adjoint Schrödinger operator `-½ ∑ᵢ Δ_{xᵢ} + V`, acting as the identity on
spin, on `L²((ℝ³ × {↑, ↓})^N)`, realized from functions that are smooth of bounded support in
the positions for every spin configuration. -/
def IsSpinSchrodingerOperator {N : ℕ} (V : ElectronConfig N → ℝ)
    (H : Lp ℂ 2 (spinMeasure N) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure N)) : Prop :=
  IsSelfAdjointRealization (spinMeasure N)
    {f | ∀ s : SpinConfig N, (fun x => f (x, s)) ∈ smoothBoundedSupport N}
    (fun f z => kineticTerm (fun x => f (x, z.2)) z.1 + (V z.1 : ℂ) * f z) H

/-- A square-integrable spin wavefunction is antisymmetric under exchange of electrons:
`ψ(x_{π 1}, …, x_{π N}; s_{π 1}, …, s_{π N}) = sign(π) ψ(x; s)` almost everywhere, for every
permutation `π`. -/
def IsAntisymmetric {N : ℕ} (ψ : Lp ℂ 2 (spinMeasure N)) : Prop :=
  ∀ π : Equiv.Perm (Fin N),
    (fun z : ElectronConfig N × SpinConfig N => ψ (fun i => z.1 (π i), fun i => z.2 (π i)))
      =ᵐ[spinMeasure N] fun z => ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ z

/-! ## Spectra relative to a subspace -/

section Spectrum

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- The real spectrum of `A` relative to a subspace `W` (for a self-adjoint `A` reduced by `W`,
the spectrum of the part of `A` in `W`): the real `E` such that `A - E` is not a bijection from
`dom A ∩ W` onto `W`. For `W = ⊤` this is the real spectrum of `A`; a bounded inverse is automatic
for closed operators. -/
def relSpectrum (A : 𝓗 →ₗ.[ℂ] 𝓗) (W : Submodule ℂ 𝓗) : Set ℝ :=
  {E | ¬ ∀ φ ∈ W, ∃! ψ : A.domain, (ψ : 𝓗) ∈ W ∧ A ψ - (E : ℂ) • (ψ : 𝓗) = φ}

/-- The eigenspace `ker (A - E) ∩ W`, as a subspace of the domain of `A`. -/
def relEigenspace (A : 𝓗 →ₗ.[ℂ] 𝓗) (W : Submodule ℂ 𝓗) (E : ℝ) : Submodule ℂ A.domain :=
  LinearMap.ker (A.toFun - (E : ℂ) • A.domain.subtype) ⊓ W.comap A.domain.subtype

/-- The discrete spectrum relative to `W`: isolated points of `relSpectrum A W` that are
eigenvalues of finite multiplicity in `W`. -/
def relDiscreteSpectrum (A : 𝓗 →ₗ.[ℂ] 𝓗) (W : Submodule ℂ 𝓗) : Set ℝ :=
  {E | E ∈ relSpectrum A W ∧
    (∃ ε > 0, ∀ E' ∈ relSpectrum A W, |E' - E| < ε → E' = E) ∧
    relEigenspace A W E ≠ ⊥ ∧ FiniteDimensional ℂ (relEigenspace A W E)}

/-- The essential spectrum relative to `W`: the spectrum minus the discrete spectrum. -/
def relEssentialSpectrum (A : 𝓗 →ₗ.[ℂ] 𝓗) (W : Submodule ℂ 𝓗) : Set ℝ :=
  relSpectrum A W \ relDiscreteSpectrum A W

end Spectrum

end Domains.Chemistry.MolecularDynamics
