/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Sym2

/-! # Identifiability of grid-interpolated random-effect covariance -/

@[expose] public section

namespace WantedExt.Biology.GridInterpolatedCovarianceWanted

open Matrix
open scoped Kronecker

/-- One equation per unordered pair of measurements within each subject. -/
abbrev EquationIndex {n : ℕ} (m : Fin n → ℕ) :=
  Σ i : Fin n, Sym2 (Fin (m i))

/-- Upper-triangular covariance coordinates, followed by the noise-variance coordinate. -/
abbrev ParameterIndex (k : ℕ) := Sym2 (Fin k) ⊕ Unit

/-- Barycentric weights at the two endpoints of the chosen grid interval. -/
noncomputable def interpolationRow {k : ℕ} (grid : Fin k → ℝ) (t : ℝ)
    (left right : Fin k) : Fin k → ℝ :=
  fun u => if u = left then (grid right - t) / (grid right - grid left)
    else if u = right then (t - grid left) / (grid right - grid left) else 0

/-- The block-diagonal interpolation matrix, with subject-grid pairs as columns. -/
noncomputable def blockInterpolation {n k : ℕ} {m : Fin n → ℕ}
    (p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ) :
    Matrix (Σ i : Fin n, Fin (m i)) (Fin n × Fin k) ℝ :=
  (Matrix.blockDiagonal' p).submatrix id (fun iu => ⟨iu.1, iu.2⟩)

/-- Coefficients of each upper-triangular observed covariance entry. -/
noncomputable def designMatrix {n k : ℕ} {m : Fin n → ℕ}
    (p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ) :
    Matrix (EquationIndex m) (ParameterIndex k) ℝ :=
  fun row col =>
    let ab := (Sym2.sortEquiv row.2).val
    match col with
    | .inl pair =>
      let uv := (Sym2.sortEquiv pair).val
      if uv.1 = uv.2 then p row.1 ab.1 uv.1 * p row.1 ab.2 uv.1
      else p row.1 ab.1 uv.1 * p row.1 ab.2 uv.2 +
        p row.1 ab.1 uv.2 * p row.1 ab.2 uv.1
    | .inr _ => if ab.1 = ab.2 then 1 else 0

/-- Upper-triangular entries of the covariance difference and the noise-variance difference. -/
noncomputable def parameterVector {k : ℕ} (H : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) :
    ParameterIndex k → ℝ
  | .inl pair =>
    let uv := (Sym2.sortEquiv pair).val
    H uv.1 uv.2
  | .inr _ => s

/-- The observed covariance `p * D * pᵀ + s • 1` of one subject, for its `q × k` interpolation
matrix `p`, a common `k × k` grid covariance `D` and noise variance `s`, with `1` the `q × q`
identity matrix. -/
noncomputable def observedCovariance {q k : ℕ} (p : Matrix (Fin q) (Fin k) ℝ)
    (D : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  p * D * p.transpose + s • 1

/-- Equality of all observed covariances determines both admissible covariance parameters. -/
def Identifiable {n k : ℕ} {m : Fin n → ℕ}
    (p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ) : Prop :=
  ∀ (D Dhat : Matrix (Fin k) (Fin k) ℝ) (s shat : ℝ),
    D.PosSemidef → Dhat.PosSemidef → 0 ≤ s → 0 ≤ shat →
    (∀ i, observedCovariance (p i) D s = observedCovariance (p i) Dhat shat) →
    D = Dhat ∧ s = shat

/-- For arbitrary measurement times in adjacent intervals of a strictly increasing grid,
the block covariance-difference equation is equivalent to the homogeneous system whose
coefficients are `designMatrix` and whose unknowns are `parameterVector`. There are
`(∑ i, m i * (m i + 1)) / 2` equations and `k * (k + 1) / 2 + 1` unknowns.
The common grid covariance and noise variance are identifiable exactly when this matrix
has full column rank. Covariance parameters range over positive semidefinite real matrices
and nonnegative variances, including degenerate Gaussian covariances; the algebraic
equivalence needs only symmetry of the two matrices. Subjects may have different numbers
of measurements, and endpoints of grid intervals are allowed.

Source: W. Chung and Y. Cho, "Bayesian mixed models for longitudinal genetic data:
theory, concepts, and simulation studies", Genomics & Informatics 20(1) (2022), e8,
Equations (1)–(2), Lemma 1 and Theorem 1, https://doi.org/10.5808/gi.21080. -/
public theorem_wanted covariance_identifiable_iff_rank_eq (n k : ℕ) (m : Fin n → ℕ)
    (grid : Fin k → ℝ) (time : ∀ i : Fin n, Fin (m i) → ℝ)
    (left right : ∀ i : Fin n, Fin (m i) → Fin k)
    (hgrid : StrictMono grid)
    (hadjacent : ∀ i a, (right i a).val = (left i a).val + 1)
    (htime : ∀ i a, grid (left i a) ≤ time i a ∧ time i a ≤ grid (right i a)) :
    let p : ∀ i : Fin n, Matrix (Fin (m i)) (Fin k) ℝ :=
      fun i a => interpolationRow grid (time i a) (left i a) (right i a)
    let A := designMatrix p
    let P := blockInterpolation p
    Fintype.card (Σ i : Fin n, Fin (m i)) = ∑ i, m i ∧
    Fintype.card (EquationIndex m) = (∑ i, m i * (m i + 1)) / 2 ∧
    Fintype.card (ParameterIndex k) = k * (k + 1) / 2 + 1 ∧
    (∀ (D Dhat : Matrix (Fin k) (Fin k) ℝ) (s shat : ℝ),
      D.IsSymm → Dhat.IsSymm →
      (P * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (D - Dhat)) * P.transpose +
          (s - shat) • 1 = 0 ↔
        A *ᵥ parameterVector (D - Dhat) (s - shat) = 0)) ∧
    (Identifiable p ↔ A.rank = k * (k + 1) / 2 + 1)

end WantedExt.Biology.GridInterpolatedCovarianceWanted
