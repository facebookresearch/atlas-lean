/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

/-!
# Wigner–Eckart theorem for molecular spherical tensor operators

Matrix elements of the components of a rank-`k` spherical tensor operator between standard
angular-momentum bases factor into a Condon–Shortley Clebsch–Gordan coefficient divided by
`√(2j' + 1)` and a reduced matrix element independent of the magnetic quantum numbers.

## Conventions

* Angular momenta are half-integers `j = twoJ / 2` with `twoJ : ℕ`; the magnetic quantum number
  of index `i : Fin (twoJ + 1)` is `mᵢ = i - j`, so index `0` is `m = -j`.
* `SU(2)` is `Matrix.specialUnitaryGroup (Fin 2) ℂ` acting on `ℂ²` with index `0` spin up. The
  one-parameter subgroups are `exp(-i t σₐ / 2)`, written out in `rotX`, `rotY`, `rotZ`.
* `D^j` is characterized as a continuous homomorphism `SU(2) → GL(2j + 1)` whose generators
  `Jₐ = i d/dt D^j(exp(-i t σₐ / 2))|_{t = 0}` are the Condon–Shortley matrices:
  `J_z e_m = m e_m`, `J_± e_m = √((j ∓ m)(j ± m + 1)) e_{m ± 1}`. Since `SU(2)` is connected, this
  determines `D^j`; the matrix convention is `U(g) e_m = ∑_μ D^j_{μ m}(g) e_μ`.
* Clebsch–Gordan coefficients `⟨j m; k q | l M⟩` are characterized by: they vanish unless
  `|j - k| ≤ l ≤ j + k` and `j + k + l ∈ ℤ`; otherwise the coupled vectors
  `w_{l M} = ∑ ⟨j m; k q | l M⟩ e_m ⊗ e_q` carry the standard action of the total `J_z`, `J_±`,
  the top vector `w_{l l}` has norm `1`, and `⟨j j; k (l - j) | l l⟩ > 0` (Condon–Shortley phase).
* The inner product is conjugate-linear in its first argument, `⟨α' j' m'| T | α j m⟩ =
  inner (b m') (T (a m))`.
* A tensor operator is required to be defined on a dense invariant subspace `𝒟`. It is given as
  a linear map on the whole space, of which only the values on `𝒟` enter; every linear map
  `𝒟 → 𝒟` extends linearly to the whole space, so this loses no generality.

## Sources

* Carl Eckart, *The Application of Group Theory to the Quantum Dynamics of Monatomic Systems*,
  Reviews of Modern Physics 2 (1930) 305–380, https://doi.org/10.1103/revmodphys.2.305.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open scoped InnerProductSpace

/-- The group `SU(2)` of unitary `2 × 2` complex matrices of determinant `1`. -/
abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The magnetic quantum number `mᵢ = i - j` of the index `i` for angular momentum
`j = twoJ / 2`. -/
def magneticNumber (twoJ : ℕ) (i : Fin (twoJ + 1)) : ℝ :=
  (i : ℝ) - (twoJ : ℝ) / 2

/-- The matrix of `J_z` in the standard basis: `J_z e_m = m e_m`. -/
def weightMatrix (twoJ : ℕ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℝ :=
  Matrix.diagonal (magneticNumber twoJ)

/-- The matrix of the raising operator: `J_+ e_m = √((j - m)(j + m + 1)) e_{m+1}`. -/
def raiseMatrix (twoJ : ℕ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℝ :=
  fun μ m => if (μ : ℕ) = (m : ℕ) + 1 then
    Real.sqrt (((twoJ : ℝ) / 2 - magneticNumber twoJ m) *
      ((twoJ : ℝ) / 2 + magneticNumber twoJ m + 1)) else 0

/-- The matrix of the lowering operator: `J_- e_m = √((j + m)(j - m + 1)) e_{m-1}`. -/
def lowerMatrix (twoJ : ℕ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℝ :=
  fun μ m => if (μ : ℕ) + 1 = (m : ℕ) then
    Real.sqrt (((twoJ : ℝ) / 2 + magneticNumber twoJ m) *
      ((twoJ : ℝ) / 2 - magneticNumber twoJ m + 1)) else 0

/-- `J_x = (J_+ + J_-) / 2` in the standard basis. -/
def angMomX (twoJ : ℕ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ :=
  fun μ m => ((raiseMatrix twoJ μ m + lowerMatrix twoJ μ m : ℝ) : ℂ) / 2

/-- `J_y = (J_+ - J_-) / (2 i)` in the standard basis. -/
def angMomY (twoJ : ℕ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ :=
  fun μ m => ((raiseMatrix twoJ μ m - lowerMatrix twoJ μ m : ℝ) : ℂ) / (2 * Complex.I)

/-- `J_z` in the standard basis, as a complex matrix. -/
def angMomZ (twoJ : ℕ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ :=
  fun μ m => (weightMatrix twoJ μ m : ℂ)

/-- `exp(-i t σₓ / 2) = cos(t/2) I - i sin(t/2) σₓ`. -/
def rotX (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (t / 2) : ℂ), -Complex.I * (Real.sin (t / 2) : ℂ);
    -Complex.I * (Real.sin (t / 2) : ℂ), (Real.cos (t / 2) : ℂ)]

/-- `exp(-i t σ_y / 2) = cos(t/2) I - i sin(t/2) σ_y`. -/
def rotY (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (t / 2) : ℂ), -(Real.sin (t / 2) : ℂ);
    (Real.sin (t / 2) : ℂ), (Real.cos (t / 2) : ℂ)]

/-- `exp(-i t σ_z / 2) = diag(e^{-i t / 2}, e^{i t / 2})`. -/
def rotZ (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-Complex.I * (t : ℂ) / 2), 0; 0, Complex.exp (Complex.I * (t : ℂ) / 2)]

/-- `D` is the standard irreducible representation `D^j` of `SU(2)`, `j = twoJ / 2`, in the
Condon–Shortley basis: a continuous homomorphism whose generators
`Jₐ = i d/dt D(exp(-i t σₐ / 2))|_{t = 0}` are `angMomX`, `angMomY`, `angMomZ`, stated entrywise
as `d/dt D(exp(-i t σₐ / 2))|_{t = 0} = -i Jₐ`. -/
def IsStandardIrrep (twoJ : ℕ) (D : SU2 →* Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ) :
    Prop :=
  Continuous D ∧
    (∀ γ : ℝ → SU2, (∀ t, (γ t : Matrix (Fin 2) (Fin 2) ℂ) = rotX t) →
      ∀ μ m, HasDerivAt (fun t => D (γ t) μ m) (-Complex.I * angMomX twoJ μ m) 0) ∧
    (∀ γ : ℝ → SU2, (∀ t, (γ t : Matrix (Fin 2) (Fin 2) ℂ) = rotY t) →
      ∀ μ m, HasDerivAt (fun t => D (γ t) μ m) (-Complex.I * angMomY twoJ μ m) 0) ∧
    (∀ γ : ℝ → SU2, (∀ t, (γ t : Matrix (Fin 2) (Fin 2) ℂ) = rotZ t) →
      ∀ μ m, HasDerivAt (fun t => D (γ t) μ m) (-Complex.I * angMomZ twoJ μ m) 0)

/-- The coupling `|j - k| ≤ l ≤ j + k`, `j + k + l ∈ ℤ` of `j = twoJ / 2`, `k = twoK / 2` to
`l = twoL / 2`. -/
def IsAdmissibleCoupling (twoJ twoK twoL : ℕ) : Prop :=
  twoK ≤ twoJ + twoL ∧ twoJ ≤ twoK + twoL ∧ twoL ≤ twoJ + twoK ∧ Even (twoJ + twoK + twoL)

/-- The total operator `X ⊗ 1 + 1 ⊗ X` on `V^j ⊗ V^k`, applied to coefficient arrays, for one of
the families `weightMatrix`, `raiseMatrix`, `lowerMatrix`. -/
def coupledApply (twoJ twoK : ℕ) (X : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (w : Fin (twoJ + 1) × Fin (twoK + 1) → ℝ) : Fin (twoJ + 1) × Fin (twoK + 1) → ℝ :=
  fun ip => ∑ i, X twoJ ip.1 i * w (i, ip.2) + ∑ p, X twoK ip.2 p * w (ip.1, p)

/-- `cg j m k q l M` is the Condon–Shortley Clebsch–Gordan coefficient `⟨j m; k q | l M⟩` at all
half-integer arguments of the standard form. With `w_M = ∑ ⟨j m; k q | l M⟩ e_m ⊗ e_q`:
non-admissible couplings give `0`; for admissible ones the total `J_z`, `J_+`, `J_-` act on the
`w_M` by the standard matrices of angular momentum `l`, `w_l` has norm `1`, and
`⟨j j; k (l - j) | l l⟩ > 0`. These conditions determine the coefficients uniquely. -/
def IsCondonShortleyCG (cg : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ twoJ twoK twoL : ℕ,
    let w : Fin (twoL + 1) → Fin (twoJ + 1) × Fin (twoK + 1) → ℝ := fun r ip =>
      cg ((twoJ : ℝ) / 2) (magneticNumber twoJ ip.1) ((twoK : ℝ) / 2)
        (magneticNumber twoK ip.2) ((twoL : ℝ) / 2) (magneticNumber twoL r)
    (¬ IsAdmissibleCoupling twoJ twoK twoL → ∀ r, w r = 0) ∧
    (IsAdmissibleCoupling twoJ twoK twoL →
      (∀ r, coupledApply twoJ twoK weightMatrix (w r) = ∑ r', weightMatrix twoL r' r • w r') ∧
      (∀ r, coupledApply twoJ twoK raiseMatrix (w r) = ∑ r', raiseMatrix twoL r' r • w r') ∧
      (∀ r, coupledApply twoJ twoK lowerMatrix (w r) = ∑ r', lowerMatrix twoL r' r • w r') ∧
      ∑ ip, w (Fin.last twoL) ip ^ 2 = 1 ∧
      0 < cg ((twoJ : ℝ) / 2) ((twoJ : ℝ) / 2) ((twoK : ℝ) / 2)
        ((twoL : ℝ) / 2 - (twoJ : ℝ) / 2) ((twoL : ℝ) / 2) ((twoL : ℝ) / 2))

/-- `U` is a strongly continuous unitary representation of `SU(2)`. -/
def IsStronglyContinuousUnitaryRep {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (U : SU2 →* (𝓗 →L[ℂ] 𝓗)) : Prop :=
  (∀ g, U g ∈ unitary (𝓗 →L[ℂ] 𝓗)) ∧ ∀ v : 𝓗, Continuous fun g => U g v

/-- **Wigner–Eckart theorem.** Let `U` be a strongly continuous unitary representation of `SU(2)`
on a complex Hilbert space (for a molecule: rotations of all electronic and nuclear coordinates
together with spin rotations), `𝒟` a dense `U`-invariant subspace, `a` and `b` orthonormal
families in `𝒟` transforming by `D^j` and `D^{j'}`, and `T_q` (`q = -k, …, k`) a rank-`k`
spherical tensor operator on `𝒟`: `U(g) T_q U(g)⁻¹ = ∑_p D^k_{pq}(g) T_p` on `𝒟`, stated as
`U(g) T_q v = ∑_p D^k_{pq}(g) T_p U(g) v` for `v ∈ 𝒟`. Then there is a reduced matrix element
`⟨α' j' ‖ T^k ‖ α j⟩ ∈ ℂ`, independent of `m, q, m'`, with
`⟨α' j' m' | T_q | α j m⟩ = ⟨j m; k q | j' m'⟩ / √(2j' + 1) · ⟨α' j' ‖ T^k ‖ α j⟩`.
In particular a matrix element vanishes unless `m' = m + q`, `|j - k| ≤ j' ≤ j + k` and
`j + k + j' ∈ ℤ`.

Sources: Carl Eckart, *The Application of Group Theory to the Quantum Dynamics of Monatomic
Systems*, Reviews of Modern Physics 2 (1930) 305–380,
https://doi.org/10.1103/revmodphys.2.305. -/
public theorem_wanted wigner_eckart {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (twoJ twoK twoJ' : ℕ)
    (Dj : SU2 →* Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ) (hDj : IsStandardIrrep twoJ Dj)
    (Dk : SU2 →* Matrix (Fin (twoK + 1)) (Fin (twoK + 1)) ℂ) (hDk : IsStandardIrrep twoK Dk)
    (Dj' : SU2 →* Matrix (Fin (twoJ' + 1)) (Fin (twoJ' + 1)) ℂ)
    (hDj' : IsStandardIrrep twoJ' Dj')
    (cg : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (hcg : IsCondonShortleyCG cg)
    (U : SU2 →* (𝓗 →L[ℂ] 𝓗)) (hU : IsStronglyContinuousUnitaryRep U)
    (𝒟 : Submodule ℂ 𝓗) (h𝒟 : Dense (𝒟 : Set 𝓗)) (hU𝒟 : ∀ g v, v ∈ 𝒟 → U g v ∈ 𝒟)
    (a : Fin (twoJ + 1) → 𝓗) (ha : Orthonormal ℂ a) (ha𝒟 : ∀ m, a m ∈ 𝒟)
    (haU : ∀ g m, U g (a m) = ∑ μ, Dj g μ m • a μ)
    (b : Fin (twoJ' + 1) → 𝓗) (hb : Orthonormal ℂ b) (hb𝒟 : ∀ m', b m' ∈ 𝒟)
    (hbU : ∀ g m', U g (b m') = ∑ μ, Dj' g μ m' • b μ)
    (T : Fin (twoK + 1) → 𝓗 →ₗ[ℂ] 𝓗) (hT𝒟 : ∀ q v, v ∈ 𝒟 → T q v ∈ 𝒟)
    (hTU : ∀ g q v, v ∈ 𝒟 → U g (T q v) = ∑ p, Dk g p q • T p (U g v)) :
    (∃ reduced : ℂ, ∀ m q m', ⟪b m', T q (a m)⟫_ℂ =
      ((cg ((twoJ : ℝ) / 2) (magneticNumber twoJ m) ((twoK : ℝ) / 2) (magneticNumber twoK q)
        ((twoJ' : ℝ) / 2) (magneticNumber twoJ' m') / Real.sqrt ((twoJ' : ℝ) + 1) : ℝ) : ℂ) *
        reduced) ∧
    ∀ m q m', ⟪b m', T q (a m)⟫_ℂ ≠ 0 →
      magneticNumber twoJ' m' = magneticNumber twoJ m + magneticNumber twoK q ∧
        IsAdmissibleCoupling twoJ twoK twoJ'

end WantedExt.Chemistry.MolecularDynamics
