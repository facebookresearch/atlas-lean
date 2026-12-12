/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Rank-constrained Gram-matrix realization -/

@[expose] public section

open Matrix

namespace WantedExt.LinearAlgebra.Matrix.GramRealizationWanted

/-- **Rank-constrained Gram-matrix realization.** Let `m, d ≥ 1` and let `G` be a real symmetric
`m × m` matrix. There is a real `d × m` matrix `P` with `G = Pᵀ P` if and only if `G` is positive
semidefinite and `rank G ≤ d`. Moreover, any two real `d × m` matrices `P₁` and `P₂` with
`G = P₁ᵀ P₁` and `G = P₂ᵀ P₂` satisfy `P₂ = U P₁` for some `U` in the orthogonal group `O(d)`.

For real matrices, `Matrix.IsHermitian` says that `G` is symmetric, `Matrix.PosSemidef` says that
`G` is symmetric and `vᵀ G v ≥ 0` for every vector `v`, and `Matrix.orthogonalGroup (Fin d) ℝ` is
the group of real `d × d` matrices `U` with `Uᵀ U = 1`. The hypotheses `_hm` and `_hd` retain the
page's positive dimensions, excluding the degenerate empty-matrix cases. The hypothesis `_hG`
retains the page's symmetry convention; both positive semidefiniteness and a factorization
`G = Pᵀ P` already imply symmetry.

Source: A. B. Taylor, J. M. Hendrickx and F. Glineur, *Smooth strongly convex interpolation and
exact worst-case performance of first-order methods*, Mathematical Programming 161 (2017),
307–345, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
Section 3.2 of the accepted version (arXiv:1502.05666v6, pp. 12–13) states both directions of the
rank-constrained equivalence for the Gram matrix of the initial point and gradients of a
first-order method. The source notes that the factor is not unique but does not prove the
orthogonal equivalence of any two factors.
-/
public theorem_wanted gram_realization (m d : ℕ) (_hm : 1 ≤ m) (_hd : 1 ≤ d)
    (G : Matrix (Fin m) (Fin m) ℝ) (_hG : G.IsHermitian) :
    ((∃ P : Matrix (Fin d) (Fin m) ℝ, G = Pᵀ * P) ↔ G.PosSemidef ∧ G.rank ≤ d) ∧
      ∀ P₁ P₂ : Matrix (Fin d) (Fin m) ℝ, G = P₁ᵀ * P₁ → G = P₂ᵀ * P₂ →
        ∃ U ∈ orthogonalGroup (Fin d) ℝ, P₂ = U * P₁

end WantedExt.LinearAlgebra.Matrix.GramRealizationWanted
