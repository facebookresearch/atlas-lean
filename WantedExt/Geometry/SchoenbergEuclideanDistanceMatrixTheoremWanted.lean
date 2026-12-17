/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.DoubleCentering
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Schoenberg's Euclidean distance matrix theorem -/

@[expose] public section

namespace WantedExt.Geometry.DistanceGeometry

/-- **Euclidean distance matrix in a given dimension.** A real $n \times n$ matrix $D$ is a
Euclidean distance matrix in dimension $r$ if there are points $x_0, \dots, x_{n-1}$ of
$\mathbb{R}^r$ with $D_{ij} = \|x_i - x_j\|^2$ for all $i, j$.

Source: I. Dokmanić, R. Parhizkar, J. Ranieri and M. Vetterli, *Euclidean distance matrices: a short
walk through theory, algorithms and applications*, arXiv:1502.07541v1 (2015) (Abstract, p. 1, and
§II, p. 3), for matrices of squared distances between points. -/
def IsEDMInDim {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Prop :=
  ∃ x : Fin n → EuclideanSpace ℝ (Fin r), ∀ i j, D i j = ‖x i - x j‖ ^ 2

/-- **Schoenberg's Euclidean distance matrix theorem.** Let $n \ge 1$, let $D$ be a real
symmetric $n \times n$ matrix with zero diagonal, let
$J = I - \frac1n \mathbf{1}\mathbf{1}^{\mathsf T}$ be the centering matrix and
$G = -\frac12 JDJ$. Then

1. $D$ is a Euclidean distance matrix in some dimension exactly when $G$ is positive
   semidefinite;
2. if $G$ is positive semidefinite, then $D$ is a Euclidean distance matrix in dimension
   $\operatorname{rank} G$, in no smaller dimension, and $\operatorname{rank} G \le n - 1$;
3. if $G = YY^{\mathsf T}$ for a real $n \times r$ matrix $Y$ with rows $y_0, \dots, y_{n-1}$,
   then $D_{ij} = \|y_i - y_j\|^2$ for all $i, j$ and $\sum_i y_i = 0$, and if moreover
   $r = \operatorname{rank} G$, every family of points $x_0, \dots, x_{n-1}$ of $\mathbb{R}^r$
   with $D_{ij} = \|x_i - x_j\|^2$ is the image of $y_0, \dots, y_{n-1}$ under an isometry of
   $\mathbb{R}^r$;
4. $D$ is a Euclidean distance matrix in some dimension exactly when $u^{\mathsf T} D u \le 0$ for
   every real vector $u$ with $\sum_i u_i = 0$.

Source: I. Dokmanić, R. Parhizkar, J. Ranieri and M. Vetterli, *Euclidean distance matrices: a short
walk through theory, algorithms and applications*, arXiv:1502.07541v1 (2015) (Theorem 2, p. 5,
crediting J. C. Gower, for (1); §II.A–B, pp. 3–5, for the realization by the rows of a factor of $G$
and its uniqueness up to rigid motions in (3); §III, p. 9, for (4)). The source does not state (2).
-/
public theorem_wanted schoenberg_euclidean_distance_matrix :
    ∀ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → D.IsSymm → (∀ i, D i i = 0) →
      let G : Matrix (Fin n) (Fin n) ℝ :=
        (-(1 / 2 : ℝ)) • (Matrix.centering (Fin n) * D * Matrix.centering (Fin n))
      ((∃ r, IsEDMInDim D r) ↔ G.PosSemidef) ∧
      (G.PosSemidef → IsEDMInDim D G.rank ∧
        (∀ r, IsEDMInDim D r → G.rank ≤ r) ∧ G.rank ≤ n - 1) ∧
      (∀ (r : ℕ) (Y : Matrix (Fin n) (Fin r) ℝ), G = Y * Y.transpose →
        D = Matrix.sqEuclideanDistMatrix Y ∧ (∑ i, Y i = 0) ∧
        (r = G.rank → ∀ x : Fin n → EuclideanSpace ℝ (Fin r),
          (∀ i j, D i j = ‖x i - x j‖ ^ 2) →
          ∃ φ : EuclideanSpace ℝ (Fin r) ≃ᵢ EuclideanSpace ℝ (Fin r),
            ∀ i, x i = φ ((EuclideanSpace.equiv (Fin r) ℝ).symm (Y i)))) ∧
      ((∃ r, IsEDMInDim D r) ↔
        ∀ u : Fin n → ℝ, ∑ i, u i = 0 → dotProduct u (D.mulVec u) ≤ 0)

end WantedExt.Geometry.DistanceGeometry
