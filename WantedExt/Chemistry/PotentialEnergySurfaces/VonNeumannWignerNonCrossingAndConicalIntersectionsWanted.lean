/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Domains.Chemistry.PotentialEnergySurfaces.PESModels

/-! # Von Neumann–Wigner non-crossing rule and Teller's conical intersections -/

@[expose] public section

open Domains.Chemistry.PotentialEnergySurfaces

namespace WantedExt.Chemistry.PotentialEnergySurfaces

open Filter Topology Asymptotics
open scoped ContDiff

/-- Coordinates on the space `𝒮ₙ` of real symmetric `n × n` matrices: the entries `a i j` with
`i ≤ j`. This is a real vector space of dimension `n (n + 1) / 2`; any norm on it is equivalent
to the Frobenius norm restricted to `𝒮ₙ`. -/
abbrev SymCoords (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ

/-- The real symmetric matrix with upper-triangular entries `a`. -/
def symMatrixOfCoords {n : ℕ} (a : SymCoords n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), (le_total i j).resolve_left h⟩

/-- Real coordinates on the space `ℋₙ` of complex Hermitian `n × n` matrices: the real diagonal
entries and the complex entries strictly above the diagonal. This is a real vector space of
dimension `n²`. -/
abbrev HermCoords (n : ℕ) := (Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → ℂ)

/-- The complex Hermitian matrix with real diagonal `a.1` and upper off-diagonal entries `a.2`;
entries below the diagonal are the complex conjugates. -/
def hermMatrixOfCoords {n : ℕ} (a : HermCoords n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if h : i = j then (a.1 i : ℂ)
    else if h' : i < j then a.2 ⟨(i, j), h'⟩
    else star (a.2 ⟨(j, i), (lt_or_gt_of_ne h).resolve_left h'⟩)

/-- The real coordinates of a Hermitian coordinate vector: diagonal entries, then real parts and
imaginary parts of the upper off-diagonal entries. -/
def hermRealCoords {n : ℕ} (a : HermCoords n) :
    (Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}) ⊕ {p : Fin n × Fin n // p.1 < p.2} → ℝ :=
  Sum.elim (Sum.elim a.1 fun p => (a.2 p).re) fun p => (a.2 p).im

/-- `Σ_ℝ ⊆ 𝒮ₙ`: real symmetric matrices with a repeated eigenvalue (a root of multiplicity at
least `2` of the characteristic polynomial). -/
def realDegenerateSet (n : ℕ) : Set (SymCoords n) :=
  {a | ∃ μ : ℝ, 2 ≤ Polynomial.rootMultiplicity μ (symMatrixOfCoords a).charpoly}

/-- `Σ_ℂ ⊆ ℋₙ`: complex Hermitian matrices with a repeated eigenvalue. -/
def complexDegenerateSet (n : ℕ) : Set (HermCoords n) :=
  {a | ∃ μ : ℂ, 2 ≤ Polynomial.rootMultiplicity μ (hermMatrixOfCoords a).charpoly}

open Classical in
/-- The eigenvalue multiplicity pattern of a matrix: the multiset of multiplicities of the
distinct roots of its characteristic polynomial. For real symmetric and complex Hermitian
matrices, whose characteristic polynomials split, it is a partition of `n`. -/
noncomputable def multiplicityPattern {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : Multiset ℕ :=
  A.charpoly.roots.toFinset.val.map fun μ => A.charpoly.roots.count μ

/-- The stratum of `𝒮ₙ` of real symmetric matrices with multiplicity pattern `κ`. -/
noncomputable def realStratum (n : ℕ) (κ : Multiset ℕ) : Set (SymCoords n) :=
  {a | multiplicityPattern (symMatrixOfCoords a) = κ}

/-- The stratum of `ℋₙ` of complex Hermitian matrices with multiplicity pattern `κ`. -/
noncomputable def complexStratum (n : ℕ) (κ : Multiset ℕ) : Set (HermCoords n) :=
  {a | multiplicityPattern (hermMatrixOfCoords a) = κ}

/-- Part 1, real symmetric case (von Neumann–Wigner codimension count). For `n ≥ 2`, the set
`Σ_ℝ` of real symmetric matrices with a repeated eigenvalue is the zero set of a real polynomial
in the matrix entries (hence a closed semialgebraic set), and is the finite union of the strata
with a given multiplicity pattern `κ ≠ (1, …, 1)`. Each stratum is a smooth embedded submanifold
of `𝒮ₙ` of codimension `∑_{k ∈ κ} (k (k + 1) / 2 - 1)`: an eigenvalue of multiplicity `k` costs
codimension `k (k + 1) / 2 - 1`. The generic stratum (one eigenvalue of multiplicity exactly
`2`, all others simple) has codimension `2` and is open and dense in `Σ_ℝ`.

Sources: J. von Neumann and E. P. Wigner, *Über das Verhalten von Eigenwerten bei adiabatischen
Prozessen*, in *The Collected Works of Eugene Paul Wigner*, Springer (1993), pp. 294–297,
<https://doi.org/10.1007/978-3-662-02781-3_20>. -/
public theorem_wanted realDegenerateSet_codimension (n : ℕ) (hn : 2 ≤ n) :
    (∃ P : MvPolynomial {p : Fin n × Fin n // p.1 ≤ p.2} ℝ,
      realDegenerateSet n = {a | MvPolynomial.eval a P = 0}) ∧
    IsClosed (realDegenerateSet n) ∧
    {κ : Multiset ℕ | κ.sum = n ∧ 0 ∉ κ}.Finite ∧
    (realDegenerateSet n =
      ⋃ (κ : Multiset ℕ) (_ : κ.sum = n ∧ 0 ∉ κ ∧ ∃ k ∈ κ, 2 ≤ k), realStratum n κ) ∧
    (∀ κ : Multiset ℕ, κ.sum = n → 0 ∉ κ →
      IsEmbeddedSubmanifoldOfCodim ∞ (realStratum n κ)
        (κ.map fun k => k * (k + 1) / 2 - 1).sum) ∧
    IsEmbeddedSubmanifoldOfCodim ∞ (realStratum n (2 ::ₘ Multiset.replicate (n - 2) 1)) 2 ∧
    realStratum n (2 ::ₘ Multiset.replicate (n - 2) 1) ⊆ realDegenerateSet n ∧
    (∃ O : Set (SymCoords n), IsOpen O ∧
      realStratum n (2 ::ₘ Multiset.replicate (n - 2) 1) = O ∩ realDegenerateSet n) ∧
    realDegenerateSet n ⊆ closure (realStratum n (2 ::ₘ Multiset.replicate (n - 2) 1))

/-- Part 1, complex Hermitian case. For `n ≥ 2`, the set `Σ_ℂ` of complex Hermitian matrices with
a repeated eigenvalue is the zero set of a real polynomial in the real coordinates of `ℋₙ`, is
closed, and is the finite union of the strata with multiplicity pattern `κ ≠ (1, …, 1)`. Each
stratum is a smooth embedded submanifold of `ℋₙ` of codimension `∑_{k ∈ κ} (k² - 1)`; the
generic stratum has codimension `3` and is open and dense in `Σ_ℂ`.

Sources: J. von Neumann and E. P. Wigner, *Über das Verhalten von Eigenwerten bei adiabatischen
Prozessen*, in *The Collected Works of Eugene Paul Wigner*, Springer (1993), pp. 294–297,
<https://doi.org/10.1007/978-3-662-02781-3_20>. -/
public theorem_wanted complexDegenerateSet_codimension (n : ℕ) (hn : 2 ≤ n) :
    (∃ P : MvPolynomial
        ((Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}) ⊕ {p : Fin n × Fin n // p.1 < p.2}) ℝ,
      complexDegenerateSet n = {a | MvPolynomial.eval (hermRealCoords a) P = 0}) ∧
    IsClosed (complexDegenerateSet n) ∧
    {κ : Multiset ℕ | κ.sum = n ∧ 0 ∉ κ}.Finite ∧
    (complexDegenerateSet n =
      ⋃ (κ : Multiset ℕ) (_ : κ.sum = n ∧ 0 ∉ κ ∧ ∃ k ∈ κ, 2 ≤ k), complexStratum n κ) ∧
    (∀ κ : Multiset ℕ, κ.sum = n → 0 ∉ κ →
      IsEmbeddedSubmanifoldOfCodim ∞ (complexStratum n κ) (κ.map fun k => k ^ 2 - 1).sum) ∧
    IsEmbeddedSubmanifoldOfCodim ∞
      (complexStratum n (2 ::ₘ Multiset.replicate (n - 2) 1)) 3 ∧
    complexStratum n (2 ::ₘ Multiset.replicate (n - 2) 1) ⊆ complexDegenerateSet n ∧
    (∃ O : Set (HermCoords n), IsOpen O ∧
      complexStratum n (2 ::ₘ Multiset.replicate (n - 2) 1) = O ∩ complexDegenerateSet n) ∧
    complexDegenerateSet n ⊆ closure (complexStratum n (2 ::ₘ Multiset.replicate (n - 2) 1))

/-- Part 1, the case `n = 2`: the real symmetric matrix with rows `(a, b)`, `(b, c)` has a
repeated eigenvalue iff `a = c` and `b = 0` (two conditions), while the Hermitian matrix with
rows `(a, z)`, `(z̄, c)` has a repeated eigenvalue iff `a = c`, `Re z = 0` and `Im z = 0` (three
conditions).

Sources: J. von Neumann and E. P. Wigner, *Über das Verhalten von Eigenwerten bei adiabatischen
Prozessen*, in *The Collected Works of Eugene Paul Wigner*, Springer (1993), pp. 294–297,
<https://doi.org/10.1007/978-3-662-02781-3_20>. -/
public theorem_wanted two_by_two_degenerate_iff (a b c : ℝ) (z : ℂ) :
    ((∃ μ : ℝ, 2 ≤ Polynomial.rootMultiplicity μ (!![a, b; b, c]).charpoly) ↔
      a = c ∧ b = 0) ∧
    ((∃ μ : ℂ, 2 ≤ Polynomial.rootMultiplicity μ (!![(a : ℂ), z; star z, (c : ℂ)]).charpoly) ↔
      a = c ∧ z.re = 0 ∧ z.im = 0)

/-- Part 2 (non-crossing rule). The `C¹` curves `γ : [0, 1] → 𝒮ₙ` avoiding `Σ_ℝ` form an open
and dense subset of `C¹([0, 1], 𝒮ₙ)` for the `C¹` topology: (openness) every `C¹` curve that
avoids `Σ_ℝ` has a `C¹` neighbourhood (values and one-sided derivatives within `ε`) of curves
avoiding `Σ_ℝ`; (density) every `C¹` curve is `C¹`-approximated within any `ε > 0` by a `C¹`
curve avoiding `Σ_ℝ`.

Sources: J. von Neumann and E. P. Wigner, *Über das Verhalten von Eigenwerten bei adiabatischen
Prozessen*, in *The Collected Works of Eugene Paul Wigner*, Springer (1993), pp. 294–297,
<https://doi.org/10.1007/978-3-662-02781-3_20>. -/
public theorem_wanted nonCrossing_open_dense (n : ℕ) (hn : 2 ≤ n) :
    (∀ γ : ℝ → SymCoords n, ContDiffOn ℝ 1 γ (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ realDegenerateSet n) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ γ' : ℝ → SymCoords n, ContDiffOn ℝ 1 γ' (Set.Icc 0 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ' t - γ t‖ < ε ∧
          ‖derivWithin γ' (Set.Icc 0 1) t - derivWithin γ (Set.Icc 0 1) t‖ < ε) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ' t ∉ realDegenerateSet n) ∧
    ∀ γ : ℝ → SymCoords n, ContDiffOn ℝ 1 γ (Set.Icc 0 1) → ∀ ε : ℝ, 0 < ε →
      ∃ γ' : ℝ → SymCoords n, ContDiffOn ℝ 1 γ' (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ' t - γ t‖ < ε ∧
          ‖derivWithin γ' (Set.Icc 0 1) t - derivWithin γ (Set.Icc 0 1) t‖ < ε) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ' t ∉ realDegenerateSet n

/-- Part 3 (Teller's conical intersection). Let `U ⊆ ℝ^m` be open and `H : U → 𝒮ₙ` of class `C¹`
(matrices written as arrays of entries, symmetric at every point of `U`). Suppose `H(R₀)` has the
eigenvalue `λ₀` of multiplicity exactly `2` with orthonormal eigenvectors `u₁, u₂`, put
`h_ij(q) = ⟨u_i, DH(R₀)[q] u_j⟩`, `s = (h₁₁ + h₂₂) / 2`, `ℓ₁ = (h₁₁ - h₂₂) / 2`, `ℓ₂ = h₁₂`, and
assume `ℓ₁, ℓ₂` are linearly independent. Then `m ≥ 2`, and for some `δ > 0`: near `R₀` the set
of `R ∈ U` at which `H(R)` has a repeated eigenvalue within `δ` of `λ₀` is a `C¹` submanifold of
codimension `2` through `R₀`; for `q` near `0` the eigenvalues of `H(R₀ + q)` within `δ` of `λ₀`
are exactly two (with multiplicity), labelled `E₋(q)` and `E₊(q)`, and
`E_±(q) = λ₀ + s(q) ± √(ℓ₁(q)² + ℓ₂(q)²) + o(|q|)` as `q → 0`.

Sources: E. Teller, *The Crossing of Potential Surfaces*, The Journal of Physical Chemistry 41
(1937) 109–116, <https://doi.org/10.1021/j150379a010>; J. von Neumann and E. P. Wigner, *Über
das Verhalten von Eigenwerten bei adiabatischen Prozessen*, in *The Collected Works of Eugene
Paul Wigner*, Springer (1993), pp. 294–297, <https://doi.org/10.1007/978-3-662-02781-3_20>. -/
public theorem_wanted conicalIntersection_local_form {m n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U)
    (H : EuclideanSpace ℝ (Fin m) → Fin n → Fin n → ℝ) (hH : ContDiffOn ℝ 1 H U)
    (hsym : ∀ R ∈ U, ∀ i j, H R i j = H R j i)
    (R₀ : EuclideanSpace ℝ (Fin m)) (hR₀ : R₀ ∈ U) (e₀ : ℝ)
    (hmult : Polynomial.rootMultiplicity e₀ (Matrix.of (H R₀)).charpoly = 2)
    (u : Fin 2 → Fin n → ℝ) (hu : IsOrthonormalEigenpair (Matrix.of (H R₀)) e₀ u)
    (hind : ConicalFormsIndependent H R₀ u) :
    2 ≤ m ∧ ∃ δ : ℝ, 0 < δ ∧
      IsLevelSetChartAt 1 {R ∈ U | ∃ μ : ℝ, |μ - e₀| < δ ∧
        2 ≤ Polynomial.rootMultiplicity μ (Matrix.of (H R)).charpoly} 2 R₀ ∧
      ∃ Ep Em : EuclideanSpace ℝ (Fin m) → ℝ,
        (∀ᶠ q in 𝓝 0, (Matrix.of (H (R₀ + q))).charpoly.roots.filter
          (fun μ => |μ - e₀| < δ) = {Em q, Ep q}) ∧
        (fun q => Ep q - (e₀ + conicalShift H R₀ u q +
          Real.sqrt (conicalForm₁ H R₀ u q ^ 2 + conicalForm₂ H R₀ u q ^ 2)))
          =o[𝓝 0] (fun q => ‖q‖) ∧
        (fun q => Em q - (e₀ + conicalShift H R₀ u q -
          Real.sqrt (conicalForm₁ H R₀ u q ^ 2 + conicalForm₂ H R₀ u q ^ 2)))
          =o[𝓝 0] (fun q => ‖q‖)

end WantedExt.Chemistry.PotentialEnergySurfaces
