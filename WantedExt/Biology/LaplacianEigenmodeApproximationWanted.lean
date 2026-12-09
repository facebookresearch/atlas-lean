/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Interval.Set.Basic

/-!
# Laplacian eigenmode approximation of a functional network

The symmetric normalized Laplacian of a structural connectivity matrix, its
structural eigenmodes, and the least-squares approximation of a time-resolved
functional network in the structural eigenbasis.
-/

@[expose] public section

namespace WantedExt.Biology.LaplacianEigenmodeApproximationWanted

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

/-- Node strengths `d i = ∑ j, M i j` of a connectivity matrix `M`. -/
def nodeStrength {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Fin N → ℝ :=
  fun i => ∑ j, M i j

/-- Strength matrix `K = diag(d)` of the node strengths. -/
noncomputable def strengthMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (nodeStrength M)

/-- Square-root strength matrix `K¹ᐟ² = diag(√d)`. -/
noncomputable def sqrtStrength {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i => √(nodeStrength M i))

/-- Inverse square-root strength matrix `K⁻¹ᐟ² = diag(1 / √d)`. -/
noncomputable def invSqrtStrength {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i => (√(nodeStrength M i))⁻¹)

/-- Symmetric normalized Laplacian `Q_s = K⁻¹ᐟ² (K - M) K⁻¹ᐟ²` of a connectivity
matrix `M`: `Q_As` for the structural matrix `A`, `Q_Ws t` for the functional
matrix `W t`. -/
noncomputable def symNormalizedLaplacian {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  invSqrtStrength M * (strengthMatrix M - M) * invSqrtStrength M

/-- Zero-mode eigenvector `z₀ = K¹ᐟ² 1 / ‖K¹ᐟ² 1‖`, with coordinates
`z₀ i = √dᵢ / √(∑ k, d k)`. -/
noncomputable def zeroEigenvector {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Fin N → ℝ :=
  fun i => √(nodeStrength M i) / √(∑ k, nodeStrength M k)

/-- Rayleigh-quotient weights `p i = zᵢᵀ Q zᵢ` of `Q` in the eigenbasis `Z`,
where `zᵢ` is the `i`-th column of `Z`. -/
noncomputable def rayleighWeights {N : ℕ} (Z Q : Matrix (Fin N) (Fin N) ℝ) :
    Fin N → ℝ :=
  fun i => Matrix.col Z i ⬝ᵥ (Q *ᵥ Matrix.col Z i)

/-- Eigenmode approximant `W_apx = K_W - K_W¹ᐟ² Z P Zᵀ K_W¹ᐟ²` of a functional
matrix `W` in the structural eigenbasis `Z` with diagonal weights `p`. -/
noncomputable def eigenmodeApprox {N : ℕ} (W Z : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  strengthMatrix W -
    sqrtStrength W * Z * Matrix.diagonal p * Zᵀ * sqrtStrength W

/-- **Laplacian eigenmode approximation of a functional network.**

Let `A` be a symmetric non-negative structural connectivity matrix on `N` nodes
with positive node strengths `d i = ∑ j, A i j`. Its symmetric normalized
Laplacian `Q_As = K_A⁻¹ᐟ² (K_A - A) K_A⁻¹ᐟ²` (`symNormalizedLaplacian`) has an
orthogonal eigendecomposition `Q_As = Z diag(μ) Zᵀ` with `Z` orthogonal and
eigenvalues `μ i ∈ [0, 2]`; the columns of `Z` are the structural eigenmodes.
The unnormalized Laplacian annihilates constants (`(K_A - A) *ᵥ 1 = 0`), so the
eigenvalue `0` has the eigenvector `z₀ = K_A¹ᐟ² 1 / ‖K_A¹ᐟ² 1‖`
(`zeroEigenvector`), nonzero with `Q_As *ᵥ z₀ = 0`.

For a symmetric non-negative functional connectivity matrix `W t` at time `t`
with positive strengths, the normalized functional Laplacian is
`Q_Ws t = symNormalizedLaplacian (W t)` and the eigenmode approximant is
`W_apx = K_W - K_W¹ᐟ² Z P Zᵀ K_W¹ᐟ²` (`eigenmodeApprox`): if
`Q_Ws t = Z diag(p) Zᵀ` then `eigenmodeApprox (W t) Z p = W t`, normalizing
`K_W - eigenmodeApprox` recovers `Z diag(p) Zᵀ`, and
`W t = K_W - K_W¹ᐟ² Q_Ws(t) K_W¹ᐟ²` inverts the normalization.

For every orthogonal `Z`, the least-squares weights
`P t = argmin_{P diagonal} ‖Q_Ws t - Z P Zᵀ‖_F` are uniquely the Rayleigh
quotients `diag(z₁ᵀ Q_Ws z₁, …, z_Nᵀ Q_Ws z_N)` (`rayleighWeights`): they
minimize the Frobenius norm over all diagonal weight matrices, and any diagonal
`p` attaining a value no larger than theirs equals them. The source's remark
that modes with larger eigenvalues oscillate more strongly across edges is
qualitative context.

`0 < N` supplies the source's node count and time is `t : ℝ`, the standard
conditions the page leaves implicit.

Source: P. Tewarie, B. Prasse, J. Meier, et al., "Predicting time-resolved
electrophysiological brain networks from structural eigenmodes", Human Brain
Mapping 43 (2022) 4475–4491, Section 2.5, Equations (3)–(6),
https://doi.org/10.1002/hbm.25967. -/
theorem_wanted laplacian_eigenmode_approximation
    (N : ℕ) (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (hA_symm : A.IsSymm)
    (hA_nonneg : ∀ i j, 0 ≤ A i j)
    (hA_pos : ∀ i, 0 < nodeStrength A i)
    (W : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hW_symm : ∀ t, (W t).IsSymm)
    (hW_nonneg : ∀ t i j, 0 ≤ W t i j)
    (hW_pos : ∀ t i, 0 < nodeStrength (W t) i) :
    (∃ Z : Matrix (Fin N) (Fin N) ℝ, ∃ μ : Fin N → ℝ,
      Z ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧
      symNormalizedLaplacian A = Z * Matrix.diagonal μ * Zᵀ ∧
      (∀ i, μ i ∈ Set.Icc 0 2) ∧
      (∀ i, symNormalizedLaplacian A *ᵥ Matrix.col Z i = μ i • Matrix.col Z i) ∧
      (strengthMatrix A - A) *ᵥ 1 = 0 ∧
      symNormalizedLaplacian A *ᵥ zeroEigenvector A = 0 ∧
      zeroEigenvector A ≠ 0 ∧
      (∀ t, ∀ p : Fin N → ℝ,
        symNormalizedLaplacian (W t) = Z * Matrix.diagonal p * Zᵀ →
        eigenmodeApprox (W t) Z p = W t) ∧
      (∀ t, ∀ p : Fin N → ℝ,
        invSqrtStrength (W t) *
          (strengthMatrix (W t) - eigenmodeApprox (W t) Z p) *
          invSqrtStrength (W t) = Z * Matrix.diagonal p * Zᵀ) ∧
      (∀ t, W t = strengthMatrix (W t) -
        sqrtStrength (W t) * symNormalizedLaplacian (W t) * sqrtStrength (W t))) ∧
    (∀ Z ∈ Matrix.orthogonalGroup (Fin N) ℝ, ∀ t, ∀ p : Fin N → ℝ,
      ‖symNormalizedLaplacian (W t) -
        Z * Matrix.diagonal (rayleighWeights Z (symNormalizedLaplacian (W t))) * Zᵀ‖ ≤
      ‖symNormalizedLaplacian (W t) - Z * Matrix.diagonal p * Zᵀ‖ ∧
      (‖symNormalizedLaplacian (W t) - Z * Matrix.diagonal p * Zᵀ‖ ≤
        ‖symNormalizedLaplacian (W t) -
          Z * Matrix.diagonal (rayleighWeights Z (symNormalizedLaplacian (W t))) * Zᵀ‖ →
        p = rayleighWeights Z (symNormalizedLaplacian (W t))))

end WantedExt.Biology.LaplacianEigenmodeApproximationWanted
