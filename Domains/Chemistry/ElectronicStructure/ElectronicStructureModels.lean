/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Shared definitions for asymptotic and mean-field electronic structure

Clamped-nuclei Coulomb systems in Hartree atomic units (`ħ = mₑ = e = 1`, kinetic energy
`-½ Δ`) with an explicit number `q ≥ 1` of spin states, together with the Thomas–Fermi and
Hartree–Fock energies used by the electronic-structure theorem statements.

## Conventions

* Electrons live in `Position = EuclideanSpace ℝ (Fin 3)` with Lebesgue measure; an
  `N`-electron configuration is `x : Fin N → Position` with spins `s : Fin N → Fin q`.
* Sobolev regularity is encoded by explicit weak first derivatives in `L²`
  (`HasWeakL2Derivatives`), tested against compactly supported `C¹` functions; this is the
  standard definition of `H¹`.
* The ground-state energy of `∑ᵢ (-½ Δᵢ + w(xᵢ)) + ∑_{i<j} |xᵢ - xⱼ|⁻¹ + U` is the infimum of
  its quadratic form over normalized antisymmetric `H¹` wavefunctions, which is the bottom of
  the spectrum of the form-defined (Friedrichs) self-adjoint operator.
* Integrals are Bochner integrals and infima are `sInf` on `ℝ`. For `q ≥ 1`, electron numbers
  and density constraints `λ ≥ 0`, and one-body potentials `w` that are Coulomb (`w = -V` with
  `Zₖ > 0`), in `L^{3/2} + L^∞`, or `0`, the integrals of admissible objects converge and the
  infima below are over nonempty sets bounded below. Outside those regimes Lean's total
  conventions apply: a non-integrable integrand integrates to `0`, and `sInf` of an empty or
  unbounded-below set is `0`; no physical meaning is claimed for such values.

## References

* E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
  Adv. Math. 23 (1977), 22–116.
* E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge
  University Press (2010), Chapters 3, 6 and 12.
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.ElectronicStructure

open MeasureTheory
open scoped ComplexConjugate ComplexOrder

/-- Physical space `ℝ³` with its Euclidean norm and Lebesgue measure. -/
abbrev Position : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit coordinate vector `e_a` of `ℝ³`, for `a : Fin 3`. -/
def coordinateDirection (a : Fin 3) : Position := EuclideanSpace.single a 1

/-- The unit vector of configuration space `(ℝ³)ᴺ` along coordinate `a` of electron `i`,
for `p = (i, a)`. -/
def electronCoordinateDirection {N : ℕ} (p : Fin N × Fin 3) : Fin N → Position :=
  Pi.single p.1 (coordinateDirection p.2)

/-- `u ∈ L²` has weak first derivatives `g i ∈ L²` along the directions `e i`:
`∫ u ∂_{e i} φ = -∫ (g i) φ` for every compactly supported `C¹` test function `φ`.
With `e` an orthonormal coordinate system this says `u ∈ H¹` with weak gradient `g`. -/
def HasWeakL2Derivatives {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] (e : ι → X) (u : X → ℂ) (g : ι → X → ℂ) : Prop :=
  MemLp u 2 ∧ (∀ i, MemLp (g i) 2) ∧
    ∀ φ : X → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i,
      ∫ x, u x * ((fderiv ℝ φ x (e i) : ℝ) : ℂ) = -∫ x, g i x * ((φ x : ℝ) : ℂ)

/-- The Coulomb potential `V(x) = ∑ₖ Zₖ / |x - Rₖ|` of nuclei with charges `Zₖ` at `Rₖ`. -/
def nuclearPotential {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position) (x : Position) : ℝ :=
  ∑ k, Z k / dist x (R k)

/-- The nuclear repulsion `U = ∑_{k<l} Zₖ Zₗ / |Rₖ - Rₗ|`. -/
def nuclearRepulsion {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position) : ℝ :=
  ∑ k, ∑ l, if k < l then Z k * Z l / dist (R k) (R l) else 0

/-- The electron–electron repulsion `∑_{i<j} |xᵢ - xⱼ|⁻¹` of a configuration. -/
def electronRepulsion {N : ℕ} (x : Fin N → Position) : ℝ :=
  ∑ i, ∑ j, if i < j then (dist (x i) (x j))⁻¹ else 0

/-- The direct Coulomb energy `D(f, g) = ½ ∬ f(x) g(y) |x - y|⁻¹ dx dy`. -/
def coulombEnergy (f g : Position → ℝ) : ℝ :=
  (1 / 2) * ∫ x, ∫ y, f x * g y / dist x y

/-- An `N`-electron wavefunction `Ψ(s, x)` with spins `s : Fin N → Fin q` is antisymmetric:
`Ψ(s ∘ σ, x ∘ σ) = sign(σ) Ψ(s, x)` for every permutation `σ` of the electrons. -/
def IsAntisymmetric {q N : ℕ} (Ψ : (Fin N → Fin q) → (Fin N → Position) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (s : Fin N → Fin q) (x : Fin N → Position),
    Ψ (s ∘ σ) (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * Ψ s x

/-- `Ψ` is an admissible `N`-electron state with `q` spin states: antisymmetric, normalized in
`L²((ℝ³ × {1, …, q})ᴺ)` and in `H¹` with weak gradient `G`, where `G s (i, a)` is the weak
derivative of `Ψ s` along coordinate `a` of electron `i`. -/
def IsAdmissibleState (q N : ℕ) (Ψ : (Fin N → Fin q) → (Fin N → Position) → ℂ)
    (G : (Fin N → Fin q) → (Fin N × Fin 3) → (Fin N → Position) → ℂ) : Prop :=
  IsAntisymmetric Ψ ∧ (∀ s, HasWeakL2Derivatives electronCoordinateDirection (Ψ s) (G s)) ∧
    ∑ s, ∫ x, ‖Ψ s x‖ ^ 2 = 1

/-- The quadratic form of `H = ∑ᵢ (-½ Δᵢ + w(xᵢ)) + ∑_{i<j} |xᵢ - xⱼ|⁻¹ + U` in a normalized
state `Ψ` with weak gradient `G` (Hartree atomic units, `q` spin states). -/
def manyBodyEnergy {q N : ℕ} (w : Position → ℝ) (U : ℝ)
    (Ψ : (Fin N → Fin q) → (Fin N → Position) → ℂ)
    (G : (Fin N → Fin q) → (Fin N × Fin 3) → (Fin N → Position) → ℂ) : ℝ :=
  (∑ s, ∫ x, ((1 / 2) * ∑ p, ‖G s p x‖ ^ 2 + (∑ i, w (x i)) * ‖Ψ s x‖ ^ 2 +
    electronRepulsion x * ‖Ψ s x‖ ^ 2)) + U

/-- The ground-state energy `inf spec H` of `N` electrons with `q` spin states in the one-body
potential `w`, plus the constant `U`: the infimum of `manyBodyEnergy` over admissible states
(the form domain is `H¹`). For `N = 0` it equals `U`. It equals `inf spec H` when `q ≥ 1`
and `w` is Coulomb (`w = -V`, `Zₖ > 0`), in `L^{3/2} + L^∞`, or `0`: then the set of energies
is nonempty and bounded below. Otherwise Lean's `sInf` convention may return `0`. -/
def manyBodyGroundStateEnergy (q N : ℕ) (w : Position → ℝ) (U : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ Ψ G, IsAdmissibleState q N Ψ G ∧ E = manyBodyEnergy w U Ψ G}

/-- The clamped-nuclei ground-state energy `E^Q_N(Zₖ, Rₖ)`: the bottom of the spectrum of
`∑ᵢ (-½ Δᵢ - V(xᵢ)) + ∑_{i<j} |xᵢ - xⱼ|⁻¹ + U` on `L²_as((ℝ³ × {1, …, q})ᴺ)`, nuclear
repulsion included. -/
def clampedNucleiEnergy (q N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position) : ℝ :=
  manyBodyGroundStateEnergy q N (fun x => -nuclearPotential Z R x) (nuclearRepulsion Z R)

/-- The Thomas–Fermi constant `γ_q = (3/10) (6π²/q)^{2/3}` for kinetic energy `-½ Δ`
(for `q = 2`, `γ₂ = (3/10)(3π²)^{2/3}`). -/
def thomasFermiConstant (q : ℕ) : ℝ :=
  (3 / 10) * (6 * Real.pi ^ 2 / q) ^ (2 / 3 : ℝ)

/-- `ρ` is an admissible Thomas–Fermi density: `ρ ≥ 0` and `ρ ∈ L¹ ∩ L^{5/3}(ℝ³)`. -/
def IsTFDensity (ρ : Position → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ Integrable (fun x => ρ x ^ (5 / 3 : ℝ))

/-- The Thomas–Fermi functional with nuclear repulsion,
`𝓔^TF(ρ) = γ_q ∫ ρ^{5/3} - ∫ V ρ + D(ρ, ρ) + U`. -/
def thomasFermiFunctional (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position)
    (ρ : Position → ℝ) : ℝ :=
  thomasFermiConstant q * ∫ x, ρ x ^ (5 / 3 : ℝ) - ∫ x, nuclearPotential Z R x * ρ x +
    coulombEnergy ρ ρ + nuclearRepulsion Z R

/-- The neutral Thomas–Fermi energy `E^TF(Z₁, …, Z_K; R₁, …, R_K)`: the infimum of `𝓔^TF`
over admissible densities with `∫ ρ = ∑ₖ Zₖ`. -/
def neutralTFEnergy (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position) : ℝ :=
  sInf {E : ℝ | ∃ ρ, IsTFDensity ρ ∧ ∫ x, ρ x = ∑ k, Z k ∧ E = thomasFermiFunctional q Z R ρ}

/-- The Thomas–Fermi energy `E^TF(λ; Zₖ, Rₖ)` with at most `λ` electrons: the infimum of
`𝓔^TF` over admissible densities with `∫ ρ ≤ λ`. -/
def thomasFermiEnergy (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position) (lam : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ ρ, IsTFDensity ρ ∧ ∫ x, ρ x ≤ lam ∧ E = thomasFermiFunctional q Z R ρ}

/-- The neutral atomic Thomas–Fermi energy `e(Z) = E^TF(Z; 0)` of one nucleus of charge `Z` at
the origin. -/
def atomicTFEnergy (q : ℕ) (Z : ℝ) : ℝ :=
  neutralTFEnergy q (fun _ : Fin 1 => Z) (fun _ => 0)

/-- `φ` is an admissible `N`-tuple of spin orbitals `φᵢ ∈ H¹(ℝ³; ℂ^q)` (components `φ i s`,
weak gradients `G i s`), orthonormal in `L²(ℝ³; ℂ^q)`. -/
def IsOrthonormalOrbitals (q N : ℕ) (φ : Fin N → Fin q → Position → ℂ)
    (G : Fin N → Fin q → Fin 3 → Position → ℂ) : Prop :=
  (∀ i s, HasWeakL2Derivatives coordinateDirection (φ i s) (G i s)) ∧
    ∀ i j, ∑ s, ∫ x, conj (φ i s x) * φ j s x = if i = j then 1 else 0

/-- The density `ρ(x) = ∑ᵢ ∑ₛ |φᵢ(x, s)|²` of an orbital tuple. -/
def orbitalDensity {q N : ℕ} (φ : Fin N → Fin q → Position → ℂ) (x : Position) : ℝ :=
  ∑ i, ∑ s, ‖φ i s x‖ ^ 2

/-- The `q × q` matrix kernel `γ(x, y)_{s s'} = ∑ᵢ φᵢ(x, s) conj(φᵢ(y, s'))` of the projection
onto the span of the orbitals. -/
def orbitalKernel {q N : ℕ} (φ : Fin N → Fin q → Position → ℂ) (x y : Position)
    (s s' : Fin q) : ℂ :=
  ∑ i, φ i s x * conj (φ i s' y)

/-- The Hartree–Fock energy of an orbital tuple, i.e. the energy of its Slater determinant
under the clamped-nuclei Hamiltonian:
`∑ᵢ ⟨φᵢ, (-½ Δ - V) φᵢ⟩ + ½ ∬ (ρ(x)ρ(y) - tr|γ(x,y)|²) / |x - y| + U`. -/
def hartreeFockFunctional {q N K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position)
    (φ : Fin N → Fin q → Position → ℂ) (G : Fin N → Fin q → Fin 3 → Position → ℂ) : ℝ :=
  (∑ i, ∑ s, ∫ x, ((1 / 2) * ∑ a, ‖G i s a x‖ ^ 2 - nuclearPotential Z R x * ‖φ i s x‖ ^ 2)) +
    (1 / 2) * (∫ x, ∫ y, (orbitalDensity φ x * orbitalDensity φ y -
      ∑ s, ∑ s', ‖orbitalKernel φ x y s s'‖ ^ 2) / dist x y) + nuclearRepulsion Z R

/-- The Hartree–Fock ground-state energy `E^HF(N)`: the infimum of `hartreeFockFunctional` over
admissible orthonormal `N`-tuples (equivalently over `N`-electron Slater determinants). -/
def hartreeFockEnergy (q N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position) : ℝ :=
  sInf {E : ℝ | ∃ φ G, IsOrthonormalOrbitals q N φ G ∧ E = hartreeFockFunctional Z R φ G}

/-- `(φ, G)` is a Hartree–Fock minimizer: admissible with energy `E^HF(N)`. -/
def IsHartreeFockMinimizer (q N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position)
    (φ : Fin N → Fin q → Position → ℂ) (G : Fin N → Fin q → Fin 3 → Position → ℂ) : Prop :=
  IsOrthonormalOrbitals q N φ G ∧ hartreeFockFunctional Z R φ G = hartreeFockEnergy q N Z R

/-! ### Finite-dimensional fermions

The one-particle space is `ℂ^d` with orthonormal basis `e₀, …, e_{d-1}` and `N = n + 1 ≥ 1`
fermions. An `N`-fermion vector is an antisymmetric function `Ψ : (Fin N → Fin d) → ℂ` (an
element of `⋀ᴺ ℂ^d ⊂ (ℂ^d)^{⊗N}`), and an operator on `(ℂ^d)^{⊗N}` is a matrix indexed by
`Fin N → Fin d`. -/

/-- `Γ` is an `N`-fermion density matrix, `N = n + 1`: positive semidefinite, of trace `1`,
and supported on the antisymmetric subspace, `Γ(x ∘ σ, y) = sign(σ) Γ(x, y)` for every
permutation `σ` (for Hermitian `Γ` this also gives antisymmetry in `y`). -/
def IsFermionDensityMatrix (n d : ℕ)
    (Γ : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ) : Prop :=
  Γ.PosSemidef ∧ Γ.trace = 1 ∧
    ∀ (σ : Equiv.Perm (Fin (n + 1))) (x y : Fin (n + 1) → Fin d),
      Γ (x ∘ σ) y = ((Equiv.Perm.sign σ : ℤ) : ℂ) * Γ x y

/-- `Ψ` is a normalized pure `N`-fermion state, `N = n + 1`: antisymmetric and of unit
`ℓ²`-norm. -/
def IsFermionPureState (n d : ℕ) (Ψ : (Fin (n + 1) → Fin d) → ℂ) : Prop :=
  (∀ (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → Fin d),
    Ψ (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * Ψ x) ∧ ∑ x, ‖Ψ x‖ ^ 2 = 1

/-- The one-particle reduced density matrix `γ_Γ = N tr_{2,…,N} Γ`, `N = n + 1`, normalized by
`tr γ_Γ = N`: `⟨eᵢ, γ_Γ eⱼ⟩ = N ∑_r Γ((i, r), (j, r))`, equivalently
`⟨g, γ_Γ f⟩ = tr(Γ a*(f) a(g))`. -/
def fermionOneRDM {n d : ℕ} (Γ : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ((n + 1 : ℕ) : ℂ) *
    ∑ r : Fin n → Fin d,
      Γ (Fin.cons i r : Fin (n + 1) → Fin d) (Fin.cons j r : Fin (n + 1) → Fin d)

/-- The pure-state density matrix `|Ψ⟩⟨Ψ|`, with entries `Ψ(x) conj(Ψ(y))`. -/
def pureDensityMatrix {n d : ℕ} (Ψ : (Fin (n + 1) → Fin d) → ℂ) :
    Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ :=
  Matrix.vecMulVec Ψ (star Ψ)

/-- `λ` is the decreasingly ordered spectrum of `γ`: `λ₀ ≥ λ₁ ≥ ⋯` and
`γ = U diag(λ) U*` for a unitary `U`. -/
def IsOrderedSpectrum {d : ℕ} (γ : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℝ) : Prop :=
  Antitone lam ∧ ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
    γ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U

/-- The Slater determinant of the columns `c 0, …, c n` of `U`:
`Φ(x) = (N!)^{-1/2} det[U(x l, c m)]_{l, m}`, `N = n + 1`; it is normalized when `U` is unitary
and `c` is injective. -/
def slaterDeterminant {n d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (c : Fin (n + 1) → Fin d)
    (x : Fin (n + 1) → Fin d) : ℂ :=
  ((Real.sqrt (Nat.factorial (n + 1)))⁻¹ : ℝ) * (Matrix.of fun l m => U (x l) (c m)).det

end Domains.Chemistry.ElectronicStructure
