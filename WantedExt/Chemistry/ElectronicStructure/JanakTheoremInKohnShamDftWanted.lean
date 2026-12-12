/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Janak's theorem in Kohn–Sham density-functional theory

Finite-dimensional setting: one-particle space `ℂ^d` (a finite orbital basis or real-space
grid), a Hermitian one-body matrix `h` (discretized `-½ Δ` plus external potential, Hartree
atomic units), and a real `C¹` functional `G` (for Kohn–Sham, Hartree plus exchange–correlation
energy of the density of `γ`). `G` is given on all `d × d` complex matrices, viewed as
`Fin d → Fin d → ℂ`; a `C¹` function on Hermitian matrices extends to this space by composing
with `γ ↦ (γ + γ*)/2`, so this is no loss of generality. Its gradient `∇G(γ)` is the Hermitian
matrix with `DG(γ)[A] = Re tr(∇G(γ) A)` for Hermitian `A`, and `h_γ = h + ∇G(γ)` is the
effective (Kohn–Sham) Hamiltonian. -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

/-- The density matrix `γ = ∑ᵢ nᵢ |φᵢ⟩⟨φᵢ|` of orbitals `φᵢ ∈ ℂ^d` with occupations `nᵢ`. -/
def occupationDensityMatrix {M d : ℕ} (n : Fin M → ℝ) (φ : Fin M → Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ i, (n i : ℂ) • Matrix.vecMulVec (φ i) (star (φ i))

/-- The fractional-occupation energy `E(n, φ) = ∑ᵢ nᵢ ⟨φᵢ, h φᵢ⟩ + G(γ)`. -/
def janakEnergy {M d : ℕ} (h : Matrix (Fin d) (Fin d) ℂ) (G : (Fin d → Fin d → ℂ) → ℝ)
    (n : Fin M → ℝ) (φ : Fin M → Fin d → ℂ) : ℝ :=
  ∑ i, n i * (dotProduct (star (φ i)) (h.mulVec (φ i))).re +
    G (Matrix.of.symm (occupationDensityMatrix n φ))

/-- The family `φ₁, …, φ_M` is orthonormal in `ℂ^d`. -/
def IsOrthonormalFamily {M d : ℕ} (φ : Fin M → Fin d → ℂ) : Prop :=
  ∀ i j, dotProduct (star (φ i)) (φ j) = if i = j then 1 else 0

/-- Janak's theorem, parts 1 and 2. Let `M ≤ d`, `h` Hermitian, `G` real `C¹` with Hermitian
gradient `∇G`, occupations `n ∈ [0, 1]^M` and an orthonormal family `φ`. Then at fixed orbitals
`∂E/∂nᵢ (n, φ) = ⟨φᵢ, h_γ φᵢ⟩`, and if the family is self-consistent, `h_γ φᵢ = εᵢ φᵢ` for all
`i`, then `∂E/∂nᵢ (n, φ) = εᵢ`.

Sources: J. F. Janak, *Proof that ∂E/∂nᵢ = εᵢ in density-functional theory*, Physical Review
B 18 (1978), no. 12, 7165–7168, https://doi.org/10.1103/physrevb.18.7165. -/
public theorem_wanted janak_fixed_orbitals (M d : ℕ) (hM : M ≤ d)
    (h : Matrix (Fin d) (Fin d) ℂ) (hh : h.IsHermitian) (G : (Fin d → Fin d → ℂ) → ℝ)
    (hG : ContDiff ℝ 1 G) (gradG : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hgradH : ∀ γ, (gradG γ).IsHermitian)
    (hgrad : ∀ γ A : Matrix (Fin d) (Fin d) ℂ, γ.IsHermitian → A.IsHermitian →
      fderiv ℝ G (Matrix.of.symm γ) (Matrix.of.symm A) = (Matrix.trace (gradG γ * A)).re)
    (n : Fin M → ℝ) (hn : ∀ i, n i ∈ Set.Icc 0 1) (φ : Fin M → Fin d → ℂ)
    (hφ : IsOrthonormalFamily φ) :
    (∀ i, HasDerivAt (fun t => janakEnergy h G (Function.update n i t) φ)
      (dotProduct (star (φ i))
        ((h + gradG (occupationDensityMatrix n φ)).mulVec (φ i))).re (n i)) ∧
    ∀ ε : Fin M → ℝ,
      (∀ i, (h + gradG (occupationDensityMatrix n φ)).mulVec (φ i) = (ε i : ℂ) • φ i) →
      ∀ i, HasDerivAt (fun t => janakEnergy h G (Function.update n i t) φ) (ε i) (n i)

/-- Janak's theorem, part 3. Under the hypotheses on `h` and `G` of parts 1–2, let
`U ⊆ (0, 1)^M` be open and `n ↦ φ(n)` a `C¹` map on `U` into orthonormal families that are
self-consistent for every `n ∈ U`, `h_{γ(n)} φᵢ(n) = εᵢ(n) φᵢ(n)`. Then
`𝓔(n) = E(n, φ(n))` satisfies `∂𝓔/∂nᵢ (n) = εᵢ(n)` on `U`.

Sources: J. F. Janak, *Proof that ∂E/∂nᵢ = εᵢ in density-functional theory*, Physical Review
B 18 (1978), no. 12, 7165–7168, https://doi.org/10.1103/physrevb.18.7165. -/
public theorem_wanted janak_self_consistent (M d : ℕ) (hM : M ≤ d)
    (h : Matrix (Fin d) (Fin d) ℂ) (hh : h.IsHermitian) (G : (Fin d → Fin d → ℂ) → ℝ)
    (hG : ContDiff ℝ 1 G) (gradG : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hgradH : ∀ γ, (gradG γ).IsHermitian)
    (hgrad : ∀ γ A : Matrix (Fin d) (Fin d) ℂ, γ.IsHermitian → A.IsHermitian →
      fderiv ℝ G (Matrix.of.symm γ) (Matrix.of.symm A) = (Matrix.trace (gradG γ * A)).re)
    (U : Set (Fin M → ℝ)) (hU : IsOpen U) (hU01 : ∀ n ∈ U, ∀ i, n i ∈ Set.Ioo 0 1)
    (φ : (Fin M → ℝ) → Fin M → Fin d → ℂ) (hφ : ContDiffOn ℝ 1 φ U)
    (ε : (Fin M → ℝ) → Fin M → ℝ)
    (horth : ∀ n ∈ U, IsOrthonormalFamily (φ n))
    (hscf : ∀ n ∈ U, ∀ i,
      (h + gradG (occupationDensityMatrix n (φ n))).mulVec (φ n i) = (ε n i : ℂ) • φ n i) :
    ∀ n ∈ U, ∀ i, HasDerivAt
      (fun t => janakEnergy h G (Function.update n i t) (φ (Function.update n i t)))
      (ε n i) (n i)

end WantedExt.Chemistry.ElectronicStructure
