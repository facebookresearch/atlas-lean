/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ComplexDetailedBalance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Clarke's stoichiometric network analysis extreme-current stability theorem

For a mass-action network with stoichiometric matrix `N`, reactant-complex matrix `Y` and
extreme currents `E_1, …, E_p` of its flux cone, positive steady states and rate constants are
parametrized by inverse concentrations `h > 0` and positive steady-state fluxes `v* = E j`,
and the Jacobian is `J = -V(j) diag(h)` with the current matrix `V(j) = -N diag(E j) Yᵀ`. The
characteristic polynomial of `J` has coefficients `a_m(j, h) = ∑_{|S| = m} V(j)[S] ∏_{i ∈ S} h_i`
built from principal minors, and a negative principal minor of `V(E_k)` of order at most the
rank `s` of `N` yields positive rate constants with a positive steady state that is not
linearly asymptotically stable within its stoichiometric compatibility class.

Conventions: `n` species (`Fin n`), `r` reactions (`Fin r`), `p` extreme currents (`Fin p`).
Column `j` of `Y` is the reactant complex `y_j`, and `v_j(x) = κ_j x^{y_j}` with the monomial
`Domains.Biology.Dynamics.ComplexDetailedBalance.monomial`. A Jacobian is the matrix of
partial derivatives. "Not linearly asymptotically stable within the stoichiometric
compatibility class" means that `J`, restricted to the complexified stoichiometric subspace
`im N`, has an eigenvalue with nonnegative real part. The source's closing remark that, absent
negative minors, instability can arise only through vanishing coefficients or Hurwitz
determinants is commentary; its formal content, nonnegativity of all `a_m`, is stated.

Sources: B. L. Clarke, *Stability of complex reaction networks*, Advances in Chemical Physics
43 (1980), 1–215, https://doi.org/10.1002/9780470142622.ch1.
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

open Matrix Domains.Biology.Dynamics.ComplexDetailedBalance

/-- The real stoichiometric matrix `N ∈ ℝ^{n × r}` obtained by casting the integer one.

Sources: B. L. Clarke, Advances in Chemical Physics 43 (1980), 1–215,
https://doi.org/10.1002/9780470142622.ch1. -/
noncomputable def clarkeStoich {n r : ℕ} (N : Matrix (Fin n) (Fin r) ℤ) :
    Matrix (Fin n) (Fin r) ℝ :=
  N.map (Int.cast : ℤ → ℝ)

/-- The mass-action reaction rates `v_j(x) = κ_j x^{y_j}`, where `y_j` is column `j` of `Y`.

Sources: B. L. Clarke, Advances in Chemical Physics 43 (1980), 1–215,
https://doi.org/10.1002/9780470142622.ch1. -/
noncomputable def clarkeRates {n r : ℕ} (Y : Matrix (Fin n) (Fin r) ℕ) (κ : Fin r → ℝ)
    (x : Fin n → ℝ) : Fin r → ℝ :=
  fun j ↦ κ j * monomial x (fun i ↦ Y i j)

/-- The mass-action vector field `x ↦ N v(x)`.

Sources: B. L. Clarke, Advances in Chemical Physics 43 (1980), 1–215,
https://doi.org/10.1002/9780470142622.ch1. -/
noncomputable def clarkeField {n r : ℕ} (N : Matrix (Fin n) (Fin r) ℤ)
    (Y : Matrix (Fin n) (Fin r) ℕ) (κ : Fin r → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  clarkeStoich N *ᵥ clarkeRates Y κ x

/-- The flux cone `𝒞 = {v ∈ ℝ^r_{≥ 0} : N v = 0}`.

Sources: B. L. Clarke, Advances in Chemical Physics 43 (1980), 1–215,
https://doi.org/10.1002/9780470142622.ch1. -/
def clarkeFluxCone {n r : ℕ} (N : Matrix (Fin n) (Fin r) ℤ) : Set (Fin r → ℝ) :=
  {v | (∀ j, 0 ≤ v j) ∧ clarkeStoich N *ᵥ v = 0}

/-- `e` spans an extreme ray of the flux cone: `e ∈ 𝒞`, `e ≠ 0`, and whenever `e = a + b` with
`a, b ∈ 𝒞`, the vector `a` is a multiple of `e`.

Sources: B. L. Clarke, Advances in Chemical Physics 43 (1980), 1–215,
https://doi.org/10.1002/9780470142622.ch1. -/
def ClarkeIsExtremeCurrent {n r : ℕ} (N : Matrix (Fin n) (Fin r) ℤ) (e : Fin r → ℝ) : Prop :=
  e ∈ clarkeFluxCone N ∧ e ≠ 0 ∧
    ∀ a ∈ clarkeFluxCone N, ∀ b ∈ clarkeFluxCone N, a + b = e → ∃ t : ℝ, a = t • e

/-- The columns `E_1, …, E_p` of `E` are the extreme currents: each column spans an extreme
ray of the flux cone, and every vector spanning an extreme ray is a positive multiple of
some column.

Sources: B. L. Clarke, Advances in Chemical Physics 43 (1980), 1–215,
https://doi.org/10.1002/9780470142622.ch1. -/
def ClarkeExtremeCurrents {n r p : ℕ} (N : Matrix (Fin n) (Fin r) ℤ)
    (E : Matrix (Fin r) (Fin p) ℝ) : Prop :=
  (∀ k : Fin p, ClarkeIsExtremeCurrent N (fun j ↦ E j k)) ∧
    ∀ e : Fin r → ℝ, ClarkeIsExtremeCurrent N e →
      ∃ (k : Fin p) (t : ℝ), 0 < t ∧ e = t • fun j ↦ E j k

/-- The current matrix `V(j) = -N diag(E j) Yᵀ ∈ ℝ^{n × n}` in convex coordinates `j ∈ ℝ^p`.

Sources: B. L. Clarke, Advances in Chemical Physics 43 (1980), 1–215,
https://doi.org/10.1002/9780470142622.ch1. -/
noncomputable def clarkeCurrentMatrix {n r p : ℕ} (N : Matrix (Fin n) (Fin r) ℤ)
    (Y : Matrix (Fin n) (Fin r) ℕ) (E : Matrix (Fin r) (Fin p) ℝ) (j : Fin p → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -(clarkeStoich N * Matrix.diagonal (E *ᵥ j) * (Y.map (Nat.cast : ℕ → ℝ))ᵀ)

/-- The principal minor `M[S]` of a square matrix on the rows and columns in `S`
(equal to `1` for `S = ∅`).

Sources: B. L. Clarke, Advances in Chemical Physics 43 (1980), 1–215,
https://doi.org/10.1002/9780470142622.ch1. -/
noncomputable def clarkePrincipalMinor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (M.submatrix (fun i : S ↦ (i : Fin n)) (fun i : S ↦ (i : Fin n))).det

/-- The coefficient `a_m(j, h) = ∑_{|S| = m} V(j)[S] ∏_{i ∈ S} h_i`.

Sources: B. L. Clarke, Advances in Chemical Physics 43 (1980), 1–215,
https://doi.org/10.1002/9780470142622.ch1. -/
noncomputable def clarkeCoeff {n r p : ℕ} (N : Matrix (Fin n) (Fin r) ℤ)
    (Y : Matrix (Fin n) (Fin r) ℕ)
    (E : Matrix (Fin r) (Fin p) ℝ) (j : Fin p → ℝ) (h : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
    clarkePrincipalMinor (clarkeCurrentMatrix N Y E j) S * ∏ i ∈ S, h i

/-- The polynomial `q(λ) = ∑_{m = 0}^{s} a_m(j, h) λ^{s - m}`, with `s` the rank of `N`.

Sources: B. L. Clarke, Advances in Chemical Physics 43 (1980), 1–215,
https://doi.org/10.1002/9780470142622.ch1. -/
noncomputable def clarkeReducedCharpoly {n r p : ℕ} (N : Matrix (Fin n) (Fin r) ℤ)
    (Y : Matrix (Fin n) (Fin r) ℕ) (E : Matrix (Fin r) (Fin p) ℝ) (j : Fin p → ℝ)
    (h : Fin n → ℝ) : Polynomial ℝ :=
  ∑ m ∈ Finset.range ((clarkeStoich N).rank + 1),
    Polynomial.C (clarkeCoeff N Y E j h m) * Polynomial.X ^ ((clarkeStoich N).rank - m)

/-- `J` is the Jacobian (matrix of partial derivatives `J i k = ∂F_i/∂x_k`) of `F` at `x`.

Sources: B. L. Clarke, Advances in Chemical Physics 43 (1980), 1–215,
https://doi.org/10.1002/9780470142622.ch1. -/
def ClarkeIsJacobian {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i k : Fin n, HasDerivAt (fun t : ℝ ↦ F (Function.update x k t) i) (J i k) (x k)

/-- `μ` is an eigenvalue of `J` on the complexified stoichiometric subspace `im N`: some
nonzero `w = N u` (`u ∈ ℂ^r`) has `J w = μ w`.

Sources: B. L. Clarke, Advances in Chemical Physics 43 (1980), 1–215,
https://doi.org/10.1002/9780470142622.ch1. -/
def ClarkeEigenOnStoichSubspace {n r : ℕ} (N : Matrix (Fin n) (Fin r) ℤ)
    (J : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) : Prop :=
  ∃ w : Fin n → ℂ, w ≠ 0 ∧ (∃ u : Fin r → ℂ, w = N.map (Int.cast : ℤ → ℂ) *ᵥ u) ∧
    J.map (algebraMap ℝ ℂ) *ᵥ w = μ • w

/-- Clarke, part (1), convex parametrization: for positive rate constants `κ` and a positive
steady state `x*`, put `h_i = 1 / x*_i` and `v* = v(x*)`. Then `v*` is a positive element of
the flux cone, `κ_j = v*_j ∏_i h_i^{y_{ji}}`, `v* = E j` for some `j ≥ 0`, and for every `j`
with `v* = E j` the Jacobian at `x*` is `J = -V(j) diag(h)`. Conversely every pair `h > 0`,
`v* ∈ 𝒞` with `v* > 0` arises this way from `x* = 1 / h` and `κ_j = v*_j ∏_i h_i^{y_{ji}}`.
These two maps are mutually inverse, giving the bijection of the source.

Sources: B. L. Clarke, *Stability of complex reaction networks*, Advances in Chemical Physics
43 (1980), 1–215, https://doi.org/10.1002/9780470142622.ch1. -/
public theorem_wanted clarke_convex_parametrization {n r p : ℕ} (N : Matrix (Fin n) (Fin r) ℤ)
    (Y : Matrix (Fin n) (Fin r) ℕ) (E : Matrix (Fin r) (Fin p) ℝ) :
    ClarkeExtremeCurrents N E →
      (∀ (κ : Fin r → ℝ) (xstar : Fin n → ℝ), (∀ j, 0 < κ j) → (∀ i, 0 < xstar i) →
        clarkeField N Y κ xstar = 0 →
          let h : Fin n → ℝ := fun i ↦ (xstar i)⁻¹
          let vstar : Fin r → ℝ := clarkeRates Y κ xstar
          vstar ∈ clarkeFluxCone N ∧ (∀ j, 0 < vstar j) ∧
          (∀ j, κ j = vstar j * monomial h (fun i ↦ Y i j)) ∧
          (∃ jc : Fin p → ℝ, (∀ k, 0 ≤ jc k) ∧ vstar = E *ᵥ jc) ∧
          ∀ jc : Fin p → ℝ, vstar = E *ᵥ jc →
            ClarkeIsJacobian (clarkeField N Y κ) xstar
              (-(clarkeCurrentMatrix N Y E jc) * Matrix.diagonal h)) ∧
      ∀ (h : Fin n → ℝ) (vstar : Fin r → ℝ), (∀ i, 0 < h i) → vstar ∈ clarkeFluxCone N →
        (∀ j, 0 < vstar j) →
          let κ : Fin r → ℝ := fun j ↦ vstar j * monomial h (fun i ↦ Y i j)
          let xstar : Fin n → ℝ := fun i ↦ (h i)⁻¹
          (∀ j, 0 < κ j) ∧ (∀ i, 0 < xstar i) ∧ clarkeField N Y κ xstar = 0 ∧
            clarkeRates Y κ xstar = vstar

/-- Clarke, part (2), characteristic polynomial: for `J = -V(j) diag(h)` and `s = rank N`,
`det(λ I - J) = λ^{n - s} q(λ)` with `q(λ) = ∑_{m ≤ s} a_m(j, h) λ^{s - m}`, the coefficients
`a_m` vanish for `m > s`, and the eigenvalues of `J` on the stoichiometric subspace `im N` are
exactly the complex roots of `q`. Each principal minor `V(j)[S]` is a homogeneous polynomial
of degree `|S|` in `j`.

Sources: B. L. Clarke, *Stability of complex reaction networks*, Advances in Chemical Physics
43 (1980), 1–215, https://doi.org/10.1002/9780470142622.ch1. -/
public theorem_wanted clarke_charpoly_principal_minors {n r p : ℕ}
    (N : Matrix (Fin n) (Fin r) ℤ) (Y : Matrix (Fin n) (Fin r) ℕ)
    (E : Matrix (Fin r) (Fin p) ℝ) :
    (∀ (j : Fin p → ℝ) (h : Fin n → ℝ),
      let J : Matrix (Fin n) (Fin n) ℝ := -(clarkeCurrentMatrix N Y E j) * Matrix.diagonal h
      J.charpoly = Polynomial.X ^ (n - (clarkeStoich N).rank) *
          clarkeReducedCharpoly N Y E j h ∧
        (∀ m : ℕ, (clarkeStoich N).rank < m → clarkeCoeff N Y E j h m = 0) ∧
        ∀ μ : ℂ, ClarkeEigenOnStoichSubspace N J μ ↔
          ((clarkeReducedCharpoly N Y E j h).map (algebraMap ℝ ℂ)).IsRoot μ) ∧
    ∀ S : Finset (Fin n), ∃ P : MvPolynomial (Fin p) ℝ, P.IsHomogeneous S.card ∧
      ∀ j : Fin p → ℝ, clarkePrincipalMinor (clarkeCurrentMatrix N Y E j) S =
        MvPolynomial.eval j P

/-- Clarke, part (3), extreme-current instability. For fixed `j`, some `h > 0` has
`a_m(j, h) < 0` iff some principal minor `V(j)[S]` with `|S| = m` is negative. If the network
is consistent (the flux cone contains a vector with all entries positive) and, for some
extreme current `E_k` and some `S` with `1 ≤ |S| ≤ s = rank N`, the minor of `V(E_k)` on `S`
is negative, then there are positive rate constants and a positive steady state whose
Jacobian has an eigenvalue with nonnegative real part on the stoichiometric subspace, so the
steady state is not linearly asymptotically stable within its stoichiometric compatibility
class. If no principal minor of order at most `s` of any `V(j)`, `j ≥ 0`, is negative, then
`a_m(j, h) ≥ 0` for all `j ≥ 0`, `h > 0` and `m ≤ s`.

Sources: B. L. Clarke, *Stability of complex reaction networks*, Advances in Chemical Physics
43 (1980), 1–215, https://doi.org/10.1002/9780470142622.ch1. -/
public theorem_wanted clarke_extreme_current_instability {n r p : ℕ}
    (N : Matrix (Fin n) (Fin r) ℤ) (Y : Matrix (Fin n) (Fin r) ℕ)
    (E : Matrix (Fin r) (Fin p) ℝ) :
    (∀ (j : Fin p → ℝ) (m : ℕ),
      (∃ h : Fin n → ℝ, (∀ i, 0 < h i) ∧ clarkeCoeff N Y E j h m < 0) ↔
        ∃ S : Finset (Fin n), S.card = m ∧
          clarkePrincipalMinor (clarkeCurrentMatrix N Y E j) S < 0) ∧
    (ClarkeExtremeCurrents N E → (∃ v ∈ clarkeFluxCone N, ∀ j, 0 < v j) →
      ∀ (k : Fin p) (S : Finset (Fin n)), 1 ≤ S.card → S.card ≤ (clarkeStoich N).rank →
        clarkePrincipalMinor (clarkeCurrentMatrix N Y E (Pi.single k 1)) S < 0 →
          ∃ κ : Fin r → ℝ, (∀ j, 0 < κ j) ∧ ∃ xstar : Fin n → ℝ, (∀ i, 0 < xstar i) ∧
            clarkeField N Y κ xstar = 0 ∧ ∃ J : Matrix (Fin n) (Fin n) ℝ,
              ClarkeIsJacobian (clarkeField N Y κ) xstar J ∧
                ∃ μ : ℂ, 0 ≤ μ.re ∧ ClarkeEigenOnStoichSubspace N J μ) ∧
    ((∀ j : Fin p → ℝ, (∀ k, 0 ≤ j k) → ∀ S : Finset (Fin n),
        S.card ≤ (clarkeStoich N).rank →
          0 ≤ clarkePrincipalMinor (clarkeCurrentMatrix N Y E j) S) →
      ∀ (j : Fin p → ℝ) (h : Fin n → ℝ), (∀ k, 0 ≤ j k) → (∀ i, 0 < h i) →
        ∀ m : ℕ, m ≤ (clarkeStoich N).rank → 0 ≤ clarkeCoeff N Y E j h m)

end WantedExt.Chemistry.StoichiometricKinetics
