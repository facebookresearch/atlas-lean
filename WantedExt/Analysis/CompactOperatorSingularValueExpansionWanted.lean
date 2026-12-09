/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import MathlibExt.Analysis.InnerProductSpace.CompactSelfAdjointRangeDecomposition
public import MathlibExt.Analysis.InnerProductSpace.CompactSelfAdjointMaximumPrinciple

namespace MathlibExt.Analysis.InnerProductSpace.CompactOperatorSingularValueExpansion

open Filter Topology

/-- **Singular value expansion of a compact operator.** A compact bounded linear operator
between real Hilbert spaces has a finite or countably infinite singular system with
orthonormal right and left vectors and positive, nonincreasing singular values. In the
infinite case the singular values tend to zero. For every vector, the singular expansion
converges to its image. The singular vectors satisfy both adjoint identities, their closed
spans are the orthogonal complement of the kernel and the closure of the range, and the
right vectors are eigenvectors of `A.adjoint ∘L A` with eigenvalues `s i ^ 2`. The left
vectors are obtained as `s i` inverse times `A (v i)`.

The finite alternative uses `Fin N`, including `Fin 0` for rank zero, and states that the
range has dimension `N`. The infinite alternative uses `ℕ` and states that the range is
infinite-dimensional; this does not assert countable algebraic dimension. Index `i` here
corresponds to index `i + 1` in the source's one-based enumeration.

Sources: C. Clason, *Regularization of Inverse Problems*, arXiv:2001.00617v2,
https://arxiv.org/abs/2001.00617v2, §2.3, Theorem 2.5, and §3.2, Theorem 3.9 and its proof
(pp. 21–23); B. Jin, *Computational Inverse Problems*, autumn 2024, Lecture 2, slide 4,
https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect2.pdf. -/
theorem_wanted exists_singular_value_expansion
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (hA : IsCompactOperator (A : H₁ → H₂)) :
    (∃ (N : ℕ) (s : Fin N → ℝ) (v : Fin N → H₁) (u : Fin N → H₂),
      FiniteDimensional ℝ (LinearMap.range A.toLinearMap) ∧
      Module.finrank ℝ (LinearMap.range A.toLinearMap) = N ∧
      Orthonormal ℝ v ∧ Orthonormal ℝ u ∧
      (∀ i, 0 < s i) ∧ Antitone s ∧
      (∀ x : H₁, HasSum (fun i => (s i * inner ℝ x (v i)) • u i) (A x)) ∧
      (∀ i, A (v i) = s i • u i) ∧
      (∀ i, A.adjoint (u i) = s i • v i) ∧
      (Submodule.span ℝ (Set.range v)).topologicalClosure =
        (LinearMap.ker A.toLinearMap)ᗮ ∧
      (Submodule.span ℝ (Set.range u)).topologicalClosure =
        (LinearMap.range A.toLinearMap).topologicalClosure ∧
      (∀ i, (A.adjoint ∘L A) (v i) = s i ^ 2 • v i) ∧
      ∀ i, u i = (s i)⁻¹ • A (v i)) ∨
    (∃ (s : ℕ → ℝ) (v : ℕ → H₁) (u : ℕ → H₂),
      ¬ FiniteDimensional ℝ (LinearMap.range A.toLinearMap) ∧
      Orthonormal ℝ v ∧ Orthonormal ℝ u ∧
      (∀ i, 0 < s i) ∧ Antitone s ∧
      Tendsto s atTop (𝓝 0) ∧
      (∀ x : H₁, HasSum (fun i => (s i * inner ℝ x (v i)) • u i) (A x)) ∧
      (∀ i, A (v i) = s i • u i) ∧
      (∀ i, A.adjoint (u i) = s i • v i) ∧
      (Submodule.span ℝ (Set.range v)).topologicalClosure =
        (LinearMap.ker A.toLinearMap)ᗮ ∧
      (Submodule.span ℝ (Set.range u)).topologicalClosure =
        (LinearMap.range A.toLinearMap).topologicalClosure ∧
      (∀ i, (A.adjoint ∘L A) (v i) = s i ^ 2 • v i) ∧
      ∀ i, u i = (s i)⁻¹ • A (v i))

end MathlibExt.Analysis.InnerProductSpace.CompactOperatorSingularValueExpansion
