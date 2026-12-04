/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt

/-!
# Population identities of product-projection spectral learning for tree HMMs

C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs
for Comparative Epigenomics*, arXiv:1506.01744 (2015). Section 2 defines the model, Section 3.1
Algorithm 1, Section 3.3 Assumptions 1–2 and Theorem 1, Appendix A Algorithm 2, Appendix C
Lemmas 1–4, Appendix D Theorem 2, and Appendix E Lemma 8 and Algorithm 3.

A tree HMM has one hidden state in `Fin m` and one observation in `Fin n` per node of a rooted
tree. At the first time point a node's state is drawn given its parent's state; afterwards it
is drawn given its own previous state and its parent's current state; each observation is drawn
given the state of its node. `TreeHMM.obsLaw` is the law of the observations at the first three
time points, the only data Algorithms 1 and 2 use, and `moment` takes expectations under any
weight on observation triples, so the same moments serve the population law and the empirical
law of a sample.

The results proved here are the exact population identities behind Algorithm 1.

* `TreeHMM.sum_obsLaw_mul` marginalizes every node off the root-to-`u` path: the path
  observations of the first three time points come from the tree HMM restricted to the path
  (Lemma 1 and Corollary 1).
* `pathKron_mul_pathKron` is the mixed-product rule for products over the path, so the path
  emission matrix is the Kronecker product of the node emission matrices (Lemma 4), and
  `pathKron_mul_pathKron_of_mul_eq` says that projecting every node onto a subspace that
  contains the range of its emission matrix leaves the path emission matrix unchanged.
* `TreeHMM.pathMoment13_obsLaw` and its companions write the path moments as three-view
  products through the path state at time `2`.
* `TreeHMM.symmetrizedPair_population` and `TreeHMM.symmetrizedTriple_population` are Lemma 8:
  under the path-wise rank condition, for node projections `Û^v` with every `(Û^v)ᵀ O^v`
  invertible, the projected symmetrized moments of Algorithm 1 are `∑ᵢ πᵢ θᵢ ⊗ θᵢ` and
  `∑ᵢ πᵢ θᵢ ⊗ θᵢ ⊗ θᵢ`, where `θᵢ` is the `i`-th column of `(Û^u)ᵀ O^u` and `πᵢ` is the
  weight `nodeStateLaw u i` of state `i` at node `u` at time `2`.
* `whitened_recovery` is the population form of Algorithm 3: whitening by any `W` with
  `Wᵀ M₂ W = 1` makes the columns `vᵢ = √πᵢ Wᵀ θᵢ` orthonormal, `G(vᵢ, vᵢ, vᵢ) = 1 / √πᵢ` for
  the whitened tensor `G = M₃(W, W, W)`, and `θᵢ = G(vᵢ, vᵢ, vᵢ) (Wᵀ)⁻¹ vᵢ`.

The finite-sample statements (Theorems 1 and 2) are in
`WantedExt.Biology.TreeHMMSpectralWanted`.
-/

@[expose] public section

open Matrix Finset

namespace Domains.Biology.Omics.TreeHMMSpectral

/-! ### Third-order tensors -/

section Tensor

variable {α β γ ι₁ ι₂ ι₃ κ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype κ]

/-- **Multilinear transform of a third-order tensor.** For `P : α → β → γ → ℝ` and matrices
`A`, `B`, `C` whose rows are indexed by `α`, `β`, `γ`, the entry `(i, j, k)` is
`∑ a, ∑ b, ∑ c, P a b c * A a i * B b j * C c k`, the tensor written `P(A, B, C)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 2,
paragraph "Tensors". -/
def tensorApply (P : α → β → γ → ℝ) (A : Matrix α ι₁ ℝ) (B : Matrix β ι₂ ℝ)
    (C : Matrix γ ι₃ ℝ) : ι₁ → ι₂ → ι₃ → ℝ :=
  fun i j k => ∑ a, ∑ b, ∑ c, P a b c * A a i * B b j * C c k

/-- **Sum of rank-one tensors.** For matrices `X`, `Y`, `Z` with columns indexed by `κ`, the
entry `(a, b, c)` is `∑ h, X a h * Y b h * Z c h`, the sum over `h` of the tensor products of
the `h`-th columns.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 2,
paragraph "Tensors". -/
def tripleProduct (X : Matrix α κ ℝ) (Y : Matrix β κ ℝ) (Z : Matrix γ κ ℝ) :
    α → β → γ → ℝ :=
  fun a b c => ∑ h, X a h * Y b h * Z c h

/-- **Cubic form of a third-order tensor.** For `G : α → α → α → ℝ` and `v : α → ℝ`, this is
`∑ i, ∑ j, ∑ k, G i j k * v i * v j * v k`, the value written `G(v, v, v)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.4,
Algorithm 3. -/
def tensorEval (G : α → α → α → ℝ) (v : α → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, G i j k * v i * v j * v k

private theorem sum_mul_sum_mul_sum (p : α → ℝ) (q : β → ℝ) (r : γ → ℝ) :
    (∑ a, p a) * (∑ b, q b) * (∑ c, r c) = ∑ a, ∑ b, ∑ c, p a * q b * r c := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

private theorem sum_comm_four (f : α → β → γ → κ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ h, f a b c h = ∑ h, ∑ a, ∑ b, ∑ c, f a b c h := by
  calc ∑ a, ∑ b, ∑ c, ∑ h, f a b c h = ∑ a, ∑ b, ∑ h, ∑ c, f a b c h :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ h, ∑ b, ∑ c, f a b c h := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ h, ∑ a, ∑ b, ∑ c, f a b c h := Finset.sum_comm

/-- **Multilinear transform of a sum of rank-one tensors.** Transforming
`∑ₕ Xₕ ⊗ Yₕ ⊗ Zₕ` by `(A, B, C)` gives `∑ₕ (Aᵀ X)ₕ ⊗ (Bᵀ Y)ₕ ⊗ (Cᵀ Z)ₕ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.2, proof of
Lemma 3. -/
theorem tensorApply_tripleProduct (X : Matrix α κ ℝ) (Y : Matrix β κ ℝ) (Z : Matrix γ κ ℝ)
    (A : Matrix α ι₁ ℝ) (B : Matrix β ι₂ ℝ) (C : Matrix γ ι₃ ℝ) :
    tensorApply (tripleProduct X Y Z) A B C = tripleProduct (Aᵀ * X) (Bᵀ * Y) (Cᵀ * Z) := by
  funext i j k
  simp only [tensorApply, tripleProduct, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [sum_mul_sum_mul_sum, Finset.sum_mul]
  rw [sum_comm_four]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/- **Cubic form of a sum of rank-one tensors.** For `G = ∑ₕ Xₕ ⊗ Yₕ ⊗ Zₕ`,
`G(v, v, v) = ∑ₕ (Xₕ · v) (Yₕ · v) (Zₕ · v)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.4. -/
theorem tensorEval_tripleProduct (X Y Z : Matrix α κ ℝ) (v : α → ℝ) :
    tensorEval (tripleProduct X Y Z) v = ∑ h, (Xᵀ *ᵥ v) h * (Yᵀ *ᵥ v) h * (Zᵀ *ᵥ v) h := by
  simp only [tensorEval, tripleProduct, mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [sum_mul_sum_mul_sum, Finset.sum_mul]
  rw [sum_comm_four]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

end Tensor

/-! ### Projected symmetrization (Lemma 8) -/

section Symmetrization

variable {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]

/-- **First symmetrization matrix of Algorithm 1.** For a node projection `U`, a path
projection `UH`, the co-occurrence matrix `P₂₃` of the node at time `2` with the path at time
`3`, and the co-occurrence matrix `P₁₃` of the path at times `1` and `3`, this is
`(Uᵀ P₂₃ UH) (UHᵀ P₁₃ UH)⁻¹`; Mathlib's inverse of a singular matrix is `0`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 7. -/
noncomputable def symmetrizer1 (U : Matrix ν μ ℝ) (UH : Matrix ι κ ℝ) (P23 : Matrix ν ι ℝ)
    (P13 : Matrix ι ι ℝ) : Matrix μ κ ℝ :=
  Uᵀ * P23 * UH * (UHᵀ * P13 * UH)⁻¹

/-- **Second symmetrization matrix of Algorithm 1.** For a node projection `U`, a path
projection `UH`, the co-occurrence matrix `P₂₁` of the node at time `2` with the path at time
`1`, and the co-occurrence matrix `P₃₁` of the path at times `3` and `1`, this is
`(Uᵀ P₂₁ UH) (UHᵀ P₃₁ UH)⁻¹`; Mathlib's inverse of a singular matrix is `0`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 7. -/
noncomputable def symmetrizer3 (U : Matrix ν μ ℝ) (UH : Matrix ι κ ℝ) (P21 : Matrix ν ι ℝ)
    (P31 : Matrix ι ι ℝ) : Matrix μ κ ℝ :=
  Uᵀ * P21 * UH * (UHᵀ * P31 * UH)⁻¹

/-- **Symmetrized second moment of Algorithm 1.** For a node projection `U`, a path
projection `UH`, a symmetrization matrix `S₁` and the co-occurrence matrix `P₁₂` of the path
at time `1` with the node at time `2`, this is `(X + Xᵀ) / 2` with `X = (UH S₁ᵀ)ᵀ P₁₂ U`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 8. -/
noncomputable def symmetrizedPair (U : Matrix ν μ ℝ) (UH : Matrix ι κ ℝ) (S1 : Matrix μ κ ℝ)
    (P12 : Matrix ι ν ℝ) : Matrix μ μ ℝ :=
  (1 / 2 : ℝ) • ((UH * S1ᵀ)ᵀ * P12 * U + ((UH * S1ᵀ)ᵀ * P12 * U)ᵀ)

/-- **Symmetrized third moment of Algorithm 1.** For a node projection `U`, a path projection
`UH`, symmetrization matrices `S₁`, `S₃` and the co-occurrence tensor `P₁₂₃` of the path at
time `1`, the node at time `2` and the path at time `3`, this is
`P₁₂₃(UH S₁ᵀ, U, UH S₃ᵀ)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 8. -/
def symmetrizedTriple (U : Matrix ν μ ℝ) (UH : Matrix ι κ ℝ) (S1 S3 : Matrix μ κ ℝ)
    (P123 : ι → ν → ι → ℝ) : μ → μ → μ → ℝ :=
  tensorApply P123 (UH * S1ᵀ) U (UH * S3ᵀ)

/- **First symmetrization matrix of three-view moments.** For matrices `A`, `C` (rows
indexed like `UH`), `O₂` (rows indexed like `U`) and weights `π`, put `P₂₃ = O₂ diag(π) Cᵀ` and
`P₁₃ = A Cᵀ`. If `UHᵀ C` is invertible, the first symmetrization matrix of `P₂₃` and `P₁₃` is
`Uᵀ O₂ diag(π) (UHᵀ A)⁻¹`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.3, proof of
Lemma 8. -/
theorem symmetrizer1_eq (U : Matrix ν μ ℝ) (UH A C : Matrix ι κ ℝ)
    (O2 : Matrix ν κ ℝ) (π : κ → ℝ) (hC : IsUnit (UHᵀ * C).det) :
    symmetrizer1 U UH (O2 * diagonal π * Cᵀ) (A * Cᵀ) = Uᵀ * O2 * diagonal π * (UHᵀ * A)⁻¹ := by
  have hCt : IsUnit (UHᵀ * C)ᵀ.det := by rwa [det_transpose]
  have e1 : Uᵀ * (O2 * diagonal π * Cᵀ) * UH = Uᵀ * O2 * diagonal π * (UHᵀ * C)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have e2 : UHᵀ * (A * Cᵀ) * UH = UHᵀ * A * (UHᵀ * C)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [symmetrizer1, e1, e2, Matrix.mul_inv_rev]
  calc Uᵀ * O2 * diagonal π * (UHᵀ * C)ᵀ * (((UHᵀ * C)ᵀ)⁻¹ * (UHᵀ * A)⁻¹)
      = Uᵀ * O2 * diagonal π * ((UHᵀ * C)ᵀ * ((UHᵀ * C)ᵀ)⁻¹) * (UHᵀ * A)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ hCt, Matrix.mul_one]

/- **Second symmetrization matrix of three-view moments.** For matrices `A`, `C` (rows
indexed like `UH`) and `O₂` (rows indexed like `U`), put `P₂₁ = O₂ Aᵀ` and `P₃₁ = C Aᵀ`. If
`UHᵀ A` is invertible, the second symmetrization matrix of `P₂₁` and `P₃₁` is
`Uᵀ O₂ (UHᵀ C)⁻¹`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.3, proof of
Lemma 8. -/
theorem symmetrizer3_eq (U : Matrix ν μ ℝ) (UH A C : Matrix ι κ ℝ)
    (O2 : Matrix ν κ ℝ) (hA : IsUnit (UHᵀ * A).det) :
    symmetrizer3 U UH (O2 * Aᵀ) (C * Aᵀ) = Uᵀ * O2 * (UHᵀ * C)⁻¹ := by
  have hAt : IsUnit (UHᵀ * A)ᵀ.det := by rwa [det_transpose]
  have e1 : Uᵀ * (O2 * Aᵀ) * UH = Uᵀ * O2 * (UHᵀ * A)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have e2 : UHᵀ * (C * Aᵀ) * UH = UHᵀ * C * (UHᵀ * A)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [symmetrizer3, e1, e2, Matrix.mul_inv_rev]
  calc Uᵀ * O2 * (UHᵀ * A)ᵀ * (((UHᵀ * A)ᵀ)⁻¹ * (UHᵀ * C)⁻¹)
      = Uᵀ * O2 * ((UHᵀ * A)ᵀ * ((UHᵀ * A)ᵀ)⁻¹) * (UHᵀ * C)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ hAt, Matrix.mul_one]

/-- **Symmetrized second moment of three-view moments.** For matrices `A`, `C` (rows indexed
like `UH`), `O₂` (rows indexed like `U`) and weights `π`, put `P₂₃ = O₂ diag(π) Cᵀ`,
`P₁₃ = A Cᵀ` and `P₁₂ = A O₂ᵀ`. If `UHᵀ A` and `UHᵀ C` are invertible, the symmetrized second
moment built from them is `Θ diag(π) Θᵀ` with `Θ = Uᵀ O₂`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.3,
Lemma 8. -/
theorem symmetrizedPair_eq (U : Matrix ν μ ℝ) (UH A C : Matrix ι κ ℝ)
    (O2 : Matrix ν κ ℝ) (π : κ → ℝ) (hA : IsUnit (UHᵀ * A).det)
    (hC : IsUnit (UHᵀ * C).det) :
    symmetrizedPair U UH (symmetrizer1 U UH (O2 * diagonal π * Cᵀ) (A * Cᵀ)) (A * O2ᵀ) =
      Uᵀ * O2 * diagonal π * (Uᵀ * O2)ᵀ := by
  rw [symmetrizer1_eq U UH A C O2 π hC]
  have hX : (UH * (Uᵀ * O2 * diagonal π * (UHᵀ * A)⁻¹)ᵀ)ᵀ * (A * O2ᵀ) * U =
      Uᵀ * O2 * diagonal π * (Uᵀ * O2)ᵀ := by
    rw [transpose_mul, transpose_transpose]
    calc Uᵀ * O2 * diagonal π * (UHᵀ * A)⁻¹ * UHᵀ * (A * O2ᵀ) * U
        = Uᵀ * O2 * diagonal π * ((UHᵀ * A)⁻¹ * (UHᵀ * A)) * O2ᵀ * U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [nonsing_inv_mul _ hA, Matrix.mul_one, transpose_mul, transpose_transpose]
          simp only [Matrix.mul_assoc]
  have hs : (Uᵀ * O2 * diagonal π * (Uᵀ * O2)ᵀ)ᵀ = Uᵀ * O2 * diagonal π * (Uᵀ * O2)ᵀ := by
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  rw [symmetrizedPair, hX, hs, ← two_smul ℝ, smul_smul]
  norm_num

/-- **Symmetrized third moment of three-view moments.** For matrices `A`, `C` (rows indexed
like `UH`), `O₂` (rows indexed like `U`) and weights `π`, put `P₂₃ = O₂ diag(π) Cᵀ`,
`P₁₃ = A Cᵀ`, `P₂₁ = O₂ Aᵀ`, `P₃₁ = C Aᵀ` and `P₁₂₃ = ∑ₕ Aₕ ⊗ (O₂)ₕ ⊗ Cₕ`. If `UHᵀ A` and
`UHᵀ C` are invertible, the symmetrized third moment built from them is
`∑ₕ πₕ Θₕ ⊗ Θₕ ⊗ Θₕ` with `Θ = Uᵀ O₂`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.3,
Lemma 8. -/
theorem symmetrizedTriple_eq (U : Matrix ν μ ℝ) (UH A C : Matrix ι κ ℝ)
    (O2 : Matrix ν κ ℝ) (π : κ → ℝ) (hA : IsUnit (UHᵀ * A).det)
    (hC : IsUnit (UHᵀ * C).det) :
    symmetrizedTriple U UH (symmetrizer1 U UH (O2 * diagonal π * Cᵀ) (A * Cᵀ))
        (symmetrizer3 U UH (O2 * Aᵀ) (C * Aᵀ)) (tripleProduct A O2 C) =
      tripleProduct (Uᵀ * O2 * diagonal π) (Uᵀ * O2) (Uᵀ * O2) := by
  rw [symmetrizer1_eq U UH A C O2 π hC, symmetrizer3_eq U UH A C O2 hA, symmetrizedTriple,
    tensorApply_tripleProduct]
  congr 1
  · rw [transpose_mul, transpose_transpose]
    calc Uᵀ * O2 * diagonal π * (UHᵀ * A)⁻¹ * UHᵀ * A
        = Uᵀ * O2 * diagonal π * ((UHᵀ * A)⁻¹ * (UHᵀ * A)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [nonsing_inv_mul _ hA, Matrix.mul_one]
  · rw [transpose_mul, transpose_transpose]
    calc Uᵀ * O2 * (UHᵀ * C)⁻¹ * UHᵀ * C
        = Uᵀ * O2 * ((UHᵀ * C)⁻¹ * (UHᵀ * C)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [nonsing_inv_mul _ hC, Matrix.mul_one]

end Symmetrization

/-! ### Whitening (Algorithm 3) -/

section Whitening

variable {μ : Type*} [Fintype μ] [DecidableEq μ]

/-- **Whitened recovery of the components.** Let `M₂ = Θ diag(π) Θᵀ` and
`M₃ = ∑ᵢ πᵢ θᵢ ⊗ θᵢ ⊗ θᵢ` for a square matrix `Θ` with columns `θᵢ` and weights `πᵢ > 0`, and
let `W` be a square matrix with `Wᵀ M₂ W = 1`. Put `vᵢ = √πᵢ Wᵀ θᵢ` (the columns of
`Wᵀ Θ diag(√π)`) and `G = M₃(W, W, W)`. Then the `vᵢ` are orthonormal,
`G(vᵢ, vᵢ, vᵢ) = 1 / √πᵢ`, and `θᵢ = G(vᵢ, vᵢ, vᵢ) (Wᵀ)⁻¹ vᵢ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.4,
Algorithm 3 and the proof of Lemma 11, steps 1 and 5. -/
theorem whitened_recovery (Θ : Matrix μ μ ℝ) (π : μ → ℝ) (hπ : ∀ i, 0 < π i)
    (W : Matrix μ μ ℝ) (hW : Wᵀ * (Θ * diagonal π * Θᵀ) * W = 1) (j : μ) :
    (Wᵀ * Θ * diagonal (fun i => √(π i)))ᵀ * (Wᵀ * Θ * diagonal (fun i => √(π i))) = 1 ∧
    tensorEval (tensorApply (tripleProduct (Θ * diagonal π) Θ Θ) W W W)
        (fun a => (Wᵀ * Θ * diagonal (fun i => √(π i))) a j) = (√(π j))⁻¹ ∧
    tensorEval (tensorApply (tripleProduct (Θ * diagonal π) Θ Θ) W W W)
        (fun a => (Wᵀ * Θ * diagonal (fun i => √(π i))) a j) •
      ((Wᵀ)⁻¹ *ᵥ fun a => (Wᵀ * Θ * diagonal (fun i => √(π i))) a j) = fun a => Θ a j := by
  set D2 : Matrix μ μ ℝ := diagonal fun i => √(π i)
  set Dinv : Matrix μ μ ℝ := diagonal fun i => (√(π i))⁻¹
  set N := Wᵀ * Θ * D2
  have hsqrt : ∀ i, √(π i) ≠ 0 := fun i => (Real.sqrt_pos.mpr (hπ i)).ne'
  have hsq : D2 * D2ᵀ = diagonal π := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hπ i).le
  have hNN : N * Nᵀ = 1 := by
    rw [← hW]
    simp only [N, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D2 D2ᵀ, hsq]
  have hNtN : Nᵀ * N = 1 := mul_eq_one_comm.mp hNN
  have hL : Wᵀ * Θ = N * Dinv := by
    simp only [N, D2, Dinv, Matrix.mul_assoc, diagonal_mul_diagonal]
    rw [show (fun i => √(π i) * (√(π i))⁻¹) = fun _ => (1 : ℝ) from
      funext fun i => mul_inv_cancel₀ (hsqrt i), diagonal_one, Matrix.mul_one]
  have hLN : (Wᵀ * Θ)ᵀ * N = Dinv := by
    rw [hL, transpose_mul, Matrix.mul_assoc, hNtN, Matrix.mul_one, diagonal_transpose]
  have hcol : ∀ A : Matrix μ μ ℝ, (A *ᵥ fun a => N a j) = fun h => (A * N) h j := by
    intro A
    funext h
    simp only [mulVec, dotProduct, Matrix.mul_apply]
  have hG : tensorEval (tensorApply (tripleProduct (Θ * diagonal π) Θ Θ) W W W)
      (fun a => N a j) = (√(π j))⁻¹ := by
    rw [tensorApply_tripleProduct, tensorEval_tripleProduct]
    simp only [hcol]
    have e1 : (Wᵀ * (Θ * diagonal π))ᵀ * N = diagonal π * Dinv := by
      rw [show Wᵀ * (Θ * diagonal π) = Wᵀ * Θ * diagonal π from (Matrix.mul_assoc _ _ _).symm,
        transpose_mul, diagonal_transpose, Matrix.mul_assoc, hLN]
    rw [e1, hLN]
    simp only [Dinv, diagonal_mul_diagonal, diagonal_apply]
    rw [Finset.sum_eq_single j (fun h _ hh => by simp [hh]) (by simp)]
    simp only [↓reduceIte]
    set s := √(π j) with hs
    have h2 : s * s = π j := Real.mul_self_sqrt (hπ j).le
    rw [← h2]
    field_simp [hsqrt j]
  refine ⟨hNtN, hG, ?_⟩
  rw [hG, hcol]
  have hWdet : IsUnit Wᵀ.det := by
    have hl : (Wᵀ * (Θ * diagonal π * Θᵀ)) * W = 1 := hW
    have := isUnit_det_of_left_inverse hl
    rwa [det_transpose]
  have hinv : (Wᵀ)⁻¹ * N = Θ * D2 := by
    simp only [N, ← Matrix.mul_assoc]
    rw [nonsing_inv_mul _ hWdet, Matrix.one_mul]
  rw [hinv]
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, D2, mul_diagonal]
  field_simp [hsqrt j]

end Whitening

/-! ### Products over a path -/

section PathKron

variable {V : Type*}

/-- **Restriction to a set of nodes.** For `H : Finset V` and `y : V → β`, this is the
function `v ↦ y v` on the nodes of `H`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 2, paragraph
"Meta-States and Observations". -/
def pathRestrict (H : Finset V) {β : Type*} (y : V → β) : H → β :=
  fun v => y v

/-- **Product matrix over a set of nodes.** For `H : Finset V` and node matrices
`X v : Matrix α β ℝ`, the entry `(a, h)` for `a : H → α`, `h : H → β` is
`∏ v : H, X v (a v) (h v)`, the Kronecker product `⊗_{v ∈ H} X v` with rows and columns indexed
by tuples.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 6, and Appendix C.3, Lemma 4. -/
def pathKron (H : Finset V) {α β : Type*} (X : V → Matrix α β ℝ) :
    Matrix (H → α) (H → β) ℝ :=
  of fun a h => ∏ v : H, X v (a v) (h v)

variable {α β γ : Type*}

/-- **Mixed-product rule over a path.** `(⊗ᵥ Xᵥ)(⊗ᵥ Yᵥ) = ⊗ᵥ (Xᵥ Yᵥ)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.2, proof of
Lemma 7. -/
theorem pathKron_mul_pathKron [DecidableEq V] [Fintype β] (H : Finset V) (X : V → Matrix α β ℝ)
    (Y : V → Matrix β γ ℝ) :
    pathKron H X * pathKron H Y = pathKron H fun v => X v * Y v := by
  ext a c
  simp only [pathKron, Matrix.mul_apply, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun (v : H) (j : β) => X v (a v) j * Y v j (c v)).symm

/- **Product of identity matrices.** `⊗ᵥ 1 = 1`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.2. -/
theorem pathKron_one [DecidableEq β] (H : Finset V) :
    pathKron H (fun _ => (1 : Matrix β β ℝ)) = 1 := by
  ext a h
  rw [Matrix.one_apply]
  simp only [pathKron, of_apply]
  by_cases hah : a = h
  · subst hah
    simp only [Matrix.one_apply_eq, Finset.prod_const_one, ↓reduceIte]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hah
    simp only [hah, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (Matrix.one_apply_ne hv)

/- **Transpose of a product matrix.** `(⊗ᵥ Xᵥ)ᵀ = ⊗ᵥ Xᵥᵀ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.3. -/
theorem pathKron_transpose (H : Finset V) (X : V → Matrix α β ℝ) :
    (pathKron H X)ᵀ = pathKron H fun v => (X v)ᵀ := by
  ext a h
  rfl

/- **Invertible product matrices.** If every `Xᵥ` is invertible, so is `⊗ᵥ Xᵥ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.3, proof of
Lemma 8. -/
theorem isUnit_det_pathKron [DecidableEq V] [Fintype β] [DecidableEq β] (H : Finset V)
    (X : V → Matrix β β ℝ) (hX : ∀ v, IsUnit (X v).det) : IsUnit (pathKron H X).det :=
  isUnit_det_of_right_inverse (B := pathKron H fun v => (X v)⁻¹) (by
    rw [pathKron_mul_pathKron]
    simp_rw [mul_nonsing_inv _ (hX _)]
    exact pathKron_one H)

/-- **Product projections lose nothing.** If every node matrix `Pᵥ` fixes the node emission
matrix, `Pᵥ Oᵥ = Oᵥ`, then `⊗ᵥ Pᵥ` fixes the path emission matrix `⊗ᵥ Oᵥ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3,
paragraph "Product Projections", and Appendix C.3, Lemma 4. -/
theorem pathKron_mul_pathKron_of_mul_eq [DecidableEq V] [Fintype β] (H : Finset V)
    (P : V → Matrix β β ℝ) (O : V → Matrix β γ ℝ) (hP : ∀ v, P v * O v = O v) :
    pathKron H P * pathKron H O = pathKron H O := by
  rw [pathKron_mul_pathKron]
  simp_rw [hP]

end PathKron

/-! ### Summing out nodes -/

section Kernels

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/- **Summing out a set of nodes.** Let `K v a y` be a stochastic kernel in `a` for every node
`v` and assignment `y`, and suppose that for `v ∈ S` the kernel `K v` does not depend on the
coordinate of any node `w` with `rank v ≤ rank w`. Then for every assignment `y₀`, summing
`∏ v ∈ S, K v (y v) y` over the assignments `y` that agree with `y₀` off `S` gives `1`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.1, proof of
Lemma 1. -/
theorem sum_filter_prod_kernel (rank : V → ℕ) (K : V → β → (V → β) → ℝ)
    (hK : ∀ v y, ∑ a, K v a y = 1) (S : Finset V)
    (hdep : ∀ v ∈ S, ∀ w, rank v ≤ rank w → ∀ a b y, K v a (Function.update y w b) = K v a y)
    (y₀ : V → β) :
    ∑ y ∈ univ.filter (fun y => ∀ v ∉ S, y v = y₀ v), ∏ v ∈ S, K v (y v) y = 1 := by
  induction S using Finset.strongInduction generalizing y₀ with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have hF : (univ.filter fun y : V → β => ∀ v ∉ (∅ : Finset V), y v = y₀ v) = {y₀} := by
      ext y
      simp [funext_iff]
    rw [hF, Finset.sum_singleton, Finset.prod_empty]
  · obtain ⟨w₀, hw₀, hmax⟩ := S.exists_max_image rank hne
    have hdep' : ∀ v ∈ S.erase w₀, ∀ w, rank v ≤ rank w → ∀ a b y,
        K v a (Function.update y w b) = K v a y :=
      fun v hv => hdep v (Finset.mem_of_mem_erase hv)
    rw [← ih (S.erase w₀) (Finset.erase_ssubset hw₀) hdep' y₀]
    have step1 : ∑ y ∈ univ.filter (fun y => ∀ v ∉ S, y v = y₀ v), ∏ v ∈ S, K v (y v) y =
        ∑ p ∈ (univ.filter fun y => ∀ v ∉ S.erase w₀, y v = y₀ v) ×ˢ (univ : Finset β),
          ∏ v ∈ S, K v (Function.update p.1 w₀ p.2 v) (Function.update p.1 w₀ p.2) := by
      refine Finset.sum_nbij' (fun y => (Function.update y w₀ (y₀ w₀), y w₀))
        (fun p => Function.update p.1 w₀ p.2) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hy ⊢
        intro v hv
        by_cases hvw : v = w₀
        · subst hvw
          simp
        · rw [Function.update_of_ne hvw]
          exact hy v fun hvS => hv (Finset.mem_erase.mpr ⟨hvw, hvS⟩)
      · intro p hp
        simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
          at hp ⊢
        intro v hv
        have hvw : v ≠ w₀ := fun h => hv (h ▸ hw₀)
        rw [Function.update_of_ne hvw]
        exact hp v fun h => hv (Finset.mem_of_mem_erase h)
      · intro y _
        simp
      · intro p hp
        simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hp
        have h1 : p.1 w₀ = y₀ w₀ := hp w₀ (by simp)
        refine Prod.ext ?_ ?_
        · simp only [Function.update_idem]
          rw [Function.update_eq_self_iff]
          exact h1.symm
        · simp
      · intro y _
        simp
    rw [step1, Finset.sum_product]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : ∀ a, ∏ v ∈ S, K v (Function.update y w₀ a v) (Function.update y w₀ a) =
        K w₀ a y * ∏ v ∈ S.erase w₀, K v (y v) y := by
      intro a
      rw [← Finset.mul_prod_erase S _ hw₀]
      congr 1
      · rw [Function.update_self, hdep w₀ hw₀ w₀ le_rfl a a y]
      · refine Finset.prod_congr rfl fun v hv => ?_
        have hvw : v ≠ w₀ := Finset.ne_of_mem_erase hv
        rw [Function.update_of_ne hvw,
          hdep v (Finset.mem_of_mem_erase hv) w₀ (hmax v (Finset.mem_of_mem_erase hv)) _ a y]
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_mul, hK, one_mul]

/- **Summing out the nodes off a set.** Let `K v a y` be a stochastic kernel in `a` for every
node `v` and assignment `y`, and suppose that for `v ∉ H` the kernel `K v` does not depend on
the coordinate of any node `w` with `rank v ≤ rank w`. Let `u ∈ H`, `h : H → β`, and let `F` be
equal to `c` on every assignment whose restriction to `H` is `h`. Then summing
`F y * ∏ v ∈ Hᶜ, K v (y v) y` over the assignments `y` with restriction `h` gives `c`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.1, proof of
Lemma 1. -/
theorem sum_restrict_fiber (rank : V → ℕ) (K : V → β → (V → β) → ℝ)
    (hK : ∀ v y, ∑ a, K v a y = 1) (H : Finset V)
    (hdep : ∀ v ∈ Hᶜ, ∀ w, rank v ≤ rank w → ∀ a b y, K v a (Function.update y w b) = K v a y)
    {u : V} (hu : u ∈ H) (h : H → β) (F : (V → β) → ℝ) (c : ℝ)
    (hF : ∀ y, pathRestrict H y = h → F y = c) :
    ∑ y ∈ univ.filter (fun y => pathRestrict H y = h), F y * ∏ v ∈ Hᶜ, K v (y v) y = c := by
  set y₀ : V → β := fun v => if hv : v ∈ H then h ⟨v, hv⟩ else h ⟨u, hu⟩
  have hfil : univ.filter (fun y => pathRestrict H y = h) =
      univ.filter (fun y => ∀ v ∉ Hᶜ, y v = y₀ v) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Finset.mem_compl, not_not]
    constructor
    · rintro rfl v hv
      simp [y₀, hv, pathRestrict]
    · intro hy
      funext ⟨v, hv⟩
      simp [pathRestrict, hy v hv, y₀, hv]
  have hc : ∀ y ∈ univ.filter (fun y => pathRestrict H y = h),
      F y * ∏ v ∈ Hᶜ, K v (y v) y = c * ∏ v ∈ Hᶜ, K v (y v) y :=
    fun y hy => by rw [hF y (mem_filter.mp hy).2]
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, hfil,
    sum_filter_prod_kernel rank K hK Hᶜ hdep y₀, mul_one]

end Kernels

/-! ### The tree HMM -/

/-- **Tree-structured hidden-state HMM.** Nodes `V`, hidden states `Fin m`, observations
`Fin n`. The rooted tree is given by `parent`, which is `none` exactly at `root`, with a
`depth` that increases from a parent to its child. `O v x z` is the probability that node `v`
emits `x` in state `z` (the emission matrix `Oᵛ = P(xᵛ ∣ zᵛ)`); `T v i o j` is the probability
that node `v` moves to state `j` from state `i` when its parent's current state is `o`
(`none` at the root); `W v o j` is the probability that node `v` starts in state `j` when its
parent's first state is `o` (`none` at the root). `initWeight` and `transWeight` read the root's
kernels at `none` and every other node's kernels at `some` of its parent's state.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 2, paragraph
"Probabilistic Model". -/
structure TreeHMM (V : Type*) (m n : ℕ) where
  /-- The root of the tree. -/
  root : V
  /-- The parent of a node, `none` at the root. -/
  parent : V → Option V
  parent_eq_none_iff : ∀ v, parent v = none ↔ v = root
  /-- A depth function that increases from a parent to its child. -/
  depth : V → ℕ
  depth_lt : ∀ v w, parent v = some w → depth w < depth v
  /-- Emission matrices `O v x z = P(xᵛ = x ∣ zᵛ = z)`. -/
  O : V → Matrix (Fin n) (Fin m) ℝ
  /-- Transition kernels `T v i o j = P(zᵛₜ₊₁ = j ∣ zᵛₜ = i, z^{π(v)}ₜ₊₁ = o)`. -/
  T : V → Fin m → Option (Fin m) → Fin m → ℝ
  /-- Initial kernels `W v o j = P(zᵛ₁ = j ∣ z^{π(v)}₁ = o)`. -/
  W : V → Option (Fin m) → Fin m → ℝ
  O_nonneg : ∀ v x z, 0 ≤ O v x z
  sum_O : ∀ v z, ∑ x, O v x z = 1
  T_nonneg : ∀ v i o j, 0 ≤ T v i o j
  sum_T : ∀ v i o, ∑ j, T v i o j = 1
  W_nonneg : ∀ v o j, 0 ≤ W v o j
  sum_W : ∀ v o, ∑ j, W v o j = 1

/-- **Observation triples.** The observations of all nodes at times `1`, `2` and `3`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 1. -/
abbrev ObsTriple (V : Type*) (n : ℕ) : Type _ := (V → Fin n) × (V → Fin n) × (V → Fin n)

section Moments

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- **Expectation under a weight on observation triples.** `∑ x, p x * f x`, the expectation
of `f` under the weight `p`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 2, paragraph
"Meta-States and Observations". -/
def moment (p f : ObsTriple V n → ℝ) : ℝ :=
  ∑ x, p x * f x

/-- **Empirical law of a sample.** For samples `X 0, …, X (N - 1)`, the weight of `x` is the
number of `i < N` with `X i = x`, divided by `N` (the weight is `0` when `N = 0`).

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 2, paragraph
"Meta-States and Observations". -/
noncomputable def empiricalLaw (X : ℕ → ObsTriple V n) (N : ℕ) : ObsTriple V n → ℝ :=
  fun x => (((Finset.range N).filter fun i => X i = x).card : ℝ) / N

/-- **Node co-occurrence matrix `P^{u,u}_{1,2}`.** Entry `(b, b')` is the weight of
`x¹ᵤ = b` and `x²ᵤ = b'`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 3. -/
noncomputable def nodeMoment12 (p : ObsTriple V n → ℝ) (u : V) : Matrix (Fin n) (Fin n) ℝ :=
  of fun b b' => moment p fun x => (if x.1 u = b then 1 else 0) * (if x.2.1 u = b' then 1 else 0)

/-- **Path co-occurrence matrix `P^{H,H}_{1,2}`.** Entry `(a, a')` is the weight of
`x¹|_H = a` and `x²|_H = a'`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.3,
Assumption 2. -/
noncomputable def pathMoment12 (p : ObsTriple V n → ℝ) (H : Finset V) :
    Matrix (H → Fin n) (H → Fin n) ℝ :=
  of fun a a' => moment p fun x =>
    (if pathRestrict H x.1 = a then 1 else 0) * (if pathRestrict H x.2.1 = a' then 1 else 0)

/-- **Path co-occurrence matrix `P^{H,H}_{1,3}`.** Entry `(a, c)` is the weight of
`x¹|_H = a` and `x³|_H = c`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 7. -/
noncomputable def pathMoment13 (p : ObsTriple V n → ℝ) (H : Finset V) :
    Matrix (H → Fin n) (H → Fin n) ℝ :=
  of fun a c => moment p fun x =>
    (if pathRestrict H x.1 = a then 1 else 0) * (if pathRestrict H x.2.2 = c then 1 else 0)

/-- **Co-occurrence matrix `P^{u,H}_{2,3}`.** Entry `(b, c)` is the weight of `x²ᵤ = b` and
`x³|_H = c`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 7. -/
noncomputable def moment23 (p : ObsTriple V n → ℝ) (u : V) (H : Finset V) :
    Matrix (Fin n) (H → Fin n) ℝ :=
  of fun b c => moment p fun x =>
    (if x.2.1 u = b then 1 else 0) * (if pathRestrict H x.2.2 = c then 1 else 0)

/-- **Co-occurrence matrix `P^{u,H}_{2,1}`.** Entry `(b, a)` is the weight of `x²ᵤ = b` and
`x¹|_H = a`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 7. -/
noncomputable def moment21 (p : ObsTriple V n → ℝ) (u : V) (H : Finset V) :
    Matrix (Fin n) (H → Fin n) ℝ :=
  of fun b a => moment p fun x =>
    (if x.2.1 u = b then 1 else 0) * (if pathRestrict H x.1 = a then 1 else 0)

/-- **Co-occurrence matrix `P^{H,u}_{1,2}`.** Entry `(a, b)` is the weight of `x¹|_H = a` and
`x²ᵤ = b`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 8. -/
noncomputable def moment12 (p : ObsTriple V n → ℝ) (H : Finset V) (u : V) :
    Matrix (H → Fin n) (Fin n) ℝ :=
  of fun a b => moment p fun x =>
    (if pathRestrict H x.1 = a then 1 else 0) * (if x.2.1 u = b then 1 else 0)

/-- **Co-occurrence tensor `P^{H,u,H}_{1,2,3}`.** Entry `(a, b, c)` is the weight of
`x¹|_H = a`, `x²ᵤ = b` and `x³|_H = c`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 8. -/
noncomputable def moment123 (p : ObsTriple V n → ℝ) (H : Finset V) (u : V) :
    (H → Fin n) → Fin n → (H → Fin n) → ℝ :=
  fun a b c => moment p fun x => (if pathRestrict H x.1 = a then 1 else 0) *
    (if x.2.1 u = b then 1 else 0) * (if pathRestrict H x.2.2 = c then 1 else 0)

end Moments

namespace TreeHMM

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)

/-- **Weight of the first hidden states.** `∏ v, W v (state of the parent of v) (z v)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 2 and
Appendix C.1, proof of Lemma 1. -/
def initWeight (z : V → Fin m) : ℝ :=
  ∏ v, M.W v ((M.parent v).map z) (z v)

/-- **Weight of a hidden transition.** For consecutive hidden states `z`, `z'`, this is
`∏ v, T v (z v) (state of the parent of v in z') (z' v)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 2 and
Appendix C.1, proof of Lemma 1. -/
def transWeight (z z' : V → Fin m) : ℝ :=
  ∏ v, M.T v (z v) ((M.parent v).map z') (z' v)

/-- **Weight of the emissions at one time.** `∏ v, O v (x v) (z v)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 2 and
Appendix C.1, proof of Lemma 1. -/
def emitWeight (z : V → Fin m) (x : V → Fin n) : ℝ :=
  ∏ v, M.O v (x v) (z v)

/-- **Law of the first three observations.** The probability of the observation triple
`(x¹, x², x³)`: the sum over hidden states `z₁`, `z₂`, `z₃` of
`initWeight z₁ * transWeight z₁ z₂ * transWeight z₂ z₃` times the three emission weights.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 2 and
Appendix C.1, proof of Lemma 1. -/
def obsLaw (x : ObsTriple V n) : ℝ :=
  ∑ z₁, ∑ z₂, ∑ z₃, M.initWeight z₁ * M.transWeight z₁ z₂ * M.transWeight z₂ z₃ *
    (M.emitWeight z₁ x.1 * M.emitWeight z₂ x.2.1 * M.emitWeight z₃ x.2.2)

/-- **Iterated parent.** `ancestorIter k u` applies `o ↦ o.bind parent` to `some u`
`k` times: `u` after `k` steps up the tree, `none` once the root has been passed.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3,
paragraph "Partitioning". -/
def ancestorIter (k : ℕ) (u : V) : Option V :=
  (fun o : Option V => o.bind M.parent)^[k] (some u)

open Classical in
/-- **Root-to-node path `H_u`.** The nodes `ancestorIter k u` for `k : ℕ`: the node `u` and
all its ancestors.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3,
paragraph "Partitioning". -/
noncomputable def path (u : V) : Finset V :=
  univ.filter fun v => ∃ k, M.ancestorIter k u = some v

omit [DecidableEq V] in
/- **A node lies on its own path.**

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3. -/
theorem mem_path_self (u : V) : u ∈ M.path u := by
  simp only [path, mem_filter, mem_univ, true_and]
  exact ⟨0, rfl⟩

omit [DecidableEq V] in
/- **Paths contain parents.** If `v ∈ H_u` has parent `w`, then `w ∈ H_u`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.1. -/
theorem parent_mem_path {u v w : V} (hv : v ∈ M.path u) (hw : M.parent v = some w) :
    w ∈ M.path u := by
  simp only [path, mem_filter, mem_univ, true_and] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  exact ⟨k + 1, by rw [ancestorIter, Function.iterate_succ_apply', ← ancestorIter, hk]; exact hw⟩

/-- **Parent state inside a set of nodes.** For `h : H → Fin m` and `v ∈ H`, this is
`some (h w)` when `v` has a parent `w ∈ H`, and `none` when `v` is the root or its parent is
not in `H`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.1,
Lemma 1. -/
def pathParentState (H : Finset V) (h : H → Fin m) (v : H) : Option (Fin m) :=
  (M.parent v).bind fun w => if hw : w ∈ H then some (h ⟨w, hw⟩) else none

/-- **Initial law of the path chain.** `∏ v : H, W v (parent state in h) (h v)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.1,
Lemma 1. -/
def pathInit (H : Finset V) (h : H → Fin m) : ℝ :=
  ∏ v : H, M.W v (M.pathParentState H h v) (h v)

/-- **Transition matrix of the path chain.** Entry `(h, h')` is
`∏ v : H, T v (h v) (parent state in h') (h' v)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.1,
Lemma 1. -/
def pathTrans (H : Finset V) : Matrix (H → Fin m) (H → Fin m) ℝ :=
  of fun h h' => ∏ v : H, M.T v (h v) (M.pathParentState H h' v) (h' v)

/-- **Emission matrix of the path.** `O^H = ⊗_{v ∈ H} Oᵛ`, entry `(a, h)` equal to
`∏ v : H, O v (a v) (h v)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.3,
Lemma 4. -/
def pathEmit (H : Finset V) : Matrix (H → Fin n) (H → Fin m) ℝ :=
  pathKron H M.O

theorem map_parent_eq_pathParentState {u v : V} (hv : v ∈ M.path u) (y : V → Fin m) :
    (M.parent v).map y = M.pathParentState (M.path u) (pathRestrict (M.path u) y) ⟨v, hv⟩ := by
  change (M.parent v).map y = (M.parent v).bind fun w =>
    if hw : w ∈ M.path u then some (pathRestrict (M.path u) y ⟨w, hw⟩) else none
  cases hp : M.parent v with
  | none => rfl
  | some w => simp [pathRestrict, M.parent_mem_path hv hp]

omit [Fintype V] in
theorem map_parent_update {v w : V} (h : M.depth v ≤ M.depth w) (y : V → Fin m) (b : Fin m) :
    (M.parent v).map (Function.update y w b) = (M.parent v).map y := by
  cases hp : M.parent v with
  | none => rfl
  | some p =>
    have hpw : p ≠ w := by
      rintro rfl
      have := M.depth_lt v p hp
      omega
    simp [Function.update_of_ne hpw]

theorem sum_transWeight_fiber (u : V) (z : V → Fin m) (h' : M.path u → Fin m) :
    ∑ z' ∈ univ.filter (fun z' => pathRestrict (M.path u) z' = h'), M.transWeight z z' =
      M.pathTrans (M.path u) (pathRestrict (M.path u) z) h' := by
  have hsplit : ∀ z', M.transWeight z z' =
      (∏ v ∈ M.path u, M.T v (z v) ((M.parent v).map z') (z' v)) *
        ∏ v ∈ (M.path u)ᶜ, M.T v (z v) ((M.parent v).map z') (z' v) :=
    fun z' => (Finset.prod_mul_prod_compl _ _).symm
  simp_rw [hsplit]
  refine sum_restrict_fiber M.depth (fun v a y => M.T v (z v) ((M.parent v).map y) a)
    (fun v y => M.sum_T _ _ _) _ (fun v _ w hvw a b y => by simp only [M.map_parent_update hvw])
    (M.mem_path_self u) h' _ _ fun y hy => ?_
  rw [pathTrans, of_apply, ← Finset.prod_coe_sort (M.path u)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [M.map_parent_eq_pathParentState v.2, ← hy]
  rfl

theorem sum_initWeight_fiber (u : V) (h : M.path u → Fin m) :
    ∑ z ∈ univ.filter (fun z => pathRestrict (M.path u) z = h), M.initWeight z =
      M.pathInit (M.path u) h := by
  have hsplit : ∀ z, M.initWeight z =
      (∏ v ∈ M.path u, M.W v ((M.parent v).map z) (z v)) *
        ∏ v ∈ (M.path u)ᶜ, M.W v ((M.parent v).map z) (z v) :=
    fun z => (Finset.prod_mul_prod_compl _ _).symm
  simp_rw [hsplit]
  refine sum_restrict_fiber M.depth (fun v a y => M.W v ((M.parent v).map y) a)
    (fun v y => M.sum_W _ _) _ (fun v _ w hvw a b y => by simp only [M.map_parent_update hvw])
    (M.mem_path_self u) h _ _ fun y hy => ?_
  rw [pathInit, ← Finset.prod_coe_sort (M.path u)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [M.map_parent_eq_pathParentState v.2, ← hy]
  rfl

theorem sum_emitWeight_fiber (u : V) (z : V → Fin m) (a : M.path u → Fin n) :
    ∑ x ∈ univ.filter (fun x => pathRestrict (M.path u) x = a), M.emitWeight z x =
      M.pathEmit (M.path u) a (pathRestrict (M.path u) z) := by
  have hsplit : ∀ x, M.emitWeight z x =
      (∏ v ∈ M.path u, M.O v (x v) (z v)) * ∏ v ∈ (M.path u)ᶜ, M.O v (x v) (z v) :=
    fun x => (Finset.prod_mul_prod_compl _ _).symm
  simp_rw [hsplit]
  refine sum_restrict_fiber M.depth (fun v b _ => M.O v b (z v)) (fun v _ => M.sum_O _ _) _
    (fun _ _ _ _ _ _ _ => rfl) (M.mem_path_self u) a _ _ fun y hy => ?_
  rw [pathEmit, pathKron, of_apply, ← Finset.prod_coe_sort (M.path u), ← hy]
  rfl

theorem sum_emitWeight_mul (u : V) (z : V → Fin m) (φ : (M.path u → Fin n) → ℝ) :
    ∑ x, M.emitWeight z x * φ (pathRestrict (M.path u) x) =
      ((M.pathEmit (M.path u))ᵀ *ᵥ φ) (pathRestrict (M.path u) z) := by
  rw [← Finset.sum_fiberwise univ (pathRestrict (M.path u))]
  simp only [mulVec, dotProduct, transpose_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : ∀ x ∈ univ.filter (fun x => pathRestrict (M.path u) x = a),
      M.emitWeight z x * φ (pathRestrict (M.path u) x) = M.emitWeight z x * φ a :=
    fun x hx => by rw [(mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, M.sum_emitWeight_fiber]

theorem sum_transWeight_mul (u : V) (z : V → Fin m) (φ : (M.path u → Fin m) → ℝ) :
    ∑ z', M.transWeight z z' * φ (pathRestrict (M.path u) z') =
      (M.pathTrans (M.path u) *ᵥ φ) (pathRestrict (M.path u) z) := by
  rw [← Finset.sum_fiberwise univ (pathRestrict (M.path u))]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hc : ∀ z' ∈ univ.filter (fun z' => pathRestrict (M.path u) z' = h),
      M.transWeight z z' * φ (pathRestrict (M.path u) z') = M.transWeight z z' * φ h :=
    fun z' hz => by rw [(mem_filter.mp hz).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, M.sum_transWeight_fiber]

theorem sum_initWeight_mul (u : V) (φ : (M.path u → Fin m) → ℝ) :
    ∑ z, M.initWeight z * φ (pathRestrict (M.path u) z) = ∑ h, M.pathInit (M.path u) h * φ h := by
  rw [← Finset.sum_fiberwise univ (pathRestrict (M.path u))]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hc : ∀ z ∈ univ.filter (fun z => pathRestrict (M.path u) z = h),
      M.initWeight z * φ (pathRestrict (M.path u) z) = M.initWeight z * φ h :=
    fun z hz => by rw [(mem_filter.mp hz).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, M.sum_initWeight_fiber]

/-- **Path marginal of the first three observations.** For test functions `α`, `β`, `γ` of
the observations on the root-to-`u` path `H` at times `1`, `2`, `3`,
`E[α(x¹|_H) β(x²|_H) γ(x³|_H)] = ∑ₕ ρ(h) (O^Hᵀ α)(h) (T^H (O^Hᵀ β ⊙ T^H (O^Hᵀ γ)))(h)`, where
`ρ`, `T^H`, `O^H` are the initial law, transition matrix and emission matrix of the tree HMM
restricted to `H`: the nodes off the path are summed out.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.1,
Lemma 1 and Corollary 1. -/
theorem sum_obsLaw_mul (u : V) (α β γ : (M.path u → Fin n) → ℝ) :
    moment M.obsLaw (fun x => α (pathRestrict (M.path u) x.1) * β (pathRestrict (M.path u) x.2.1) *
        γ (pathRestrict (M.path u) x.2.2)) =
      ∑ h, M.pathInit (M.path u) h * ((M.pathEmit (M.path u))ᵀ *ᵥ α) h *
        (M.pathTrans (M.path u) *ᵥ fun h₂ => ((M.pathEmit (M.path u))ᵀ *ᵥ β) h₂ *
          (M.pathTrans (M.path u) *ᵥ ((M.pathEmit (M.path u))ᵀ *ᵥ γ)) h₂) h := by
  have step : ∀ z₁ z₂ z₃, ∑ x : ObsTriple V n,
      M.initWeight z₁ * M.transWeight z₁ z₂ * M.transWeight z₂ z₃ *
        (M.emitWeight z₁ x.1 * M.emitWeight z₂ x.2.1 * M.emitWeight z₃ x.2.2) *
        (α (pathRestrict (M.path u) x.1) * β (pathRestrict (M.path u) x.2.1) *
          γ (pathRestrict (M.path u) x.2.2)) =
      M.initWeight z₁ * M.transWeight z₁ z₂ * M.transWeight z₂ z₃ *
        (((M.pathEmit (M.path u))ᵀ *ᵥ α) (pathRestrict (M.path u) z₁) *
          ((M.pathEmit (M.path u))ᵀ *ᵥ β) (pathRestrict (M.path u) z₂) *
          ((M.pathEmit (M.path u))ᵀ *ᵥ γ) (pathRestrict (M.path u) z₃)) := by
    intro z₁ z₂ z₃
    rw [← M.sum_emitWeight_mul u z₁ α, ← M.sum_emitWeight_mul u z₂ β,
      ← M.sum_emitWeight_mul u z₃ γ, sum_mul_sum_mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    ring
  have e1 : moment M.obsLaw (fun x => α (pathRestrict (M.path u) x.1) *
      β (pathRestrict (M.path u) x.2.1) * γ (pathRestrict (M.path u) x.2.2)) =
      ∑ z₁, ∑ z₂, ∑ z₃, M.initWeight z₁ * M.transWeight z₁ z₂ * M.transWeight z₂ z₃ *
        (((M.pathEmit (M.path u))ᵀ *ᵥ α) (pathRestrict (M.path u) z₁) *
          ((M.pathEmit (M.path u))ᵀ *ᵥ β) (pathRestrict (M.path u) z₂) *
          ((M.pathEmit (M.path u))ᵀ *ᵥ γ) (pathRestrict (M.path u) z₃)) := by
    simp only [moment, obsLaw, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z₃ _ => step z₁ z₂ z₃
  rw [e1]
  set A' := (M.pathEmit (M.path u))ᵀ *ᵥ α
  set B' := (M.pathEmit (M.path u))ᵀ *ᵥ β
  set C' := (M.pathEmit (M.path u))ᵀ *ᵥ γ
  calc ∑ z₁, ∑ z₂, ∑ z₃, M.initWeight z₁ * M.transWeight z₁ z₂ * M.transWeight z₂ z₃ *
        (A' (pathRestrict (M.path u) z₁) * B' (pathRestrict (M.path u) z₂) *
          C' (pathRestrict (M.path u) z₃))
      = ∑ z₁, M.initWeight z₁ * (A' (pathRestrict (M.path u) z₁) *
          ∑ z₂, M.transWeight z₁ z₂ * (B' (pathRestrict (M.path u) z₂) *
            ∑ z₃, M.transWeight z₂ z₃ * C' (pathRestrict (M.path u) z₃))) := by
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun z₃ _ => ?_
        ring
    _ = ∑ z₁, M.initWeight z₁ * (A' (pathRestrict (M.path u) z₁) *
          (M.pathTrans (M.path u) *ᵥ fun h₂ => B' h₂ * (M.pathTrans (M.path u) *ᵥ C') h₂)
            (pathRestrict (M.path u) z₁)) := by
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [← M.sum_transWeight_mul u z₁]
        refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun z₂ _ => ?_))
        rw [M.sum_transWeight_mul u z₂]
    _ = _ := by
        rw [M.sum_initWeight_mul u fun h => A' h *
          (M.pathTrans (M.path u) *ᵥ fun h₂ => B' h₂ * (M.pathTrans (M.path u) *ᵥ C') h₂) h]
        refine Finset.sum_congr rfl fun h _ => ?_
        ring

/-- **Forward three-view matrix of a path.** `A = O^H diag(ρ) T^H` on the root-to-`u` path
`H`, with `ρ = pathInit H` and `T^H = pathTrans H`: entry `(a, h)` is
`∑ h₁, O^H(a, h₁) ρ(h₁) T^H(h₁, h)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.2, proof of
Lemma 2. -/
noncomputable def forwardMatrix (u : V) : Matrix (M.path u → Fin n) (M.path u → Fin m) ℝ :=
  M.pathEmit (M.path u) * (diagonal (M.pathInit (M.path u)) * M.pathTrans (M.path u))

/-- **Backward three-view matrix of a path.** `C = O^H (T^H)ᵀ` on the root-to-`u` path `H`,
with `T^H = pathTrans H`: entry `(c, h)` is `∑ h₃, O^H(c, h₃) T^H(h, h₃)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.2, proof of
Lemma 2. -/
noncomputable def backwardMatrix (u : V) : Matrix (M.path u → Fin n) (M.path u → Fin m) ℝ :=
  M.pathEmit (M.path u) * (M.pathTrans (M.path u))ᵀ

/-- **Time-2 weights of the path states.** `π^H(h) = ∑ h₁, ρ(h₁) T^H(h₁, h)` on the
root-to-`u` path `H`, with `ρ = pathInit H` and `T^H = pathTrans H`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix B. -/
noncomputable def pathStateLaw (u : V) (h : M.path u → Fin m) : ℝ :=
  ∑ h₁, M.pathInit (M.path u) h₁ * M.pathTrans (M.path u) h₁ h

/-- **Time-2 weights of the states of node `u`.** `πᵘᵢ` is the sum of `π^H(h)`
(`pathStateLaw u`) over the path states `h` that put node `u` in state `i`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix B. -/
noncomputable def nodeStateLaw (u : V) (i : Fin m) : ℝ :=
  ∑ h ∈ univ.filter (fun h : M.path u → Fin m => h ⟨u, M.mem_path_self u⟩ = i),
    M.pathStateLaw u h

/-- **Emission matrix of node `u` from the path state.** `O₂ᵘ(b, h) = Oᵘ(b, h_u)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix B. -/
def nodeEmitPath (u : V) : Matrix (Fin n) (M.path u → Fin m) ℝ :=
  of fun b h => M.O u b (h ⟨u, M.mem_path_self u⟩)

private theorem pathEmit_transpose_mulVec_one (u : V) :
    (M.pathEmit (M.path u))ᵀ *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext h
  simp only [mulVec, dotProduct, transpose_apply, pathEmit, pathKron, of_apply, mul_one]
  rw [← Fintype.prod_sum fun (v : M.path u) b => M.O v b (h v)]
  simp [M.sum_O]

private theorem pathEmit_transpose_mulVec_node (u : V) (b : Fin n) :
    (M.pathEmit (M.path u))ᵀ *ᵥ (fun a => if a ⟨u, M.mem_path_self u⟩ = b then 1 else 0) =
      fun h => M.O u b (h ⟨u, M.mem_path_self u⟩) := by
  funext h
  set u₀ : M.path u := ⟨u, M.mem_path_self u⟩
  simp only [mulVec, dotProduct, transpose_apply, pathEmit, pathKron, of_apply]
  have e : ∀ a : M.path u → Fin n, (∏ v : M.path u, M.O v (a v) (h v)) *
      (if a u₀ = b then 1 else 0) =
      ∏ v : M.path u, (M.O v (a v) (h v) * if v = u₀ then (if a v = b then 1 else 0) else 1) := by
    intro a
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ u₀]
    simp
  rw [Finset.sum_congr rfl fun a _ => e a, ← Fintype.prod_sum fun (v : M.path u) b' =>
    M.O v b' (h v) * if v = u₀ then (if b' = b then 1 else 0) else 1]
  rw [Finset.prod_eq_single u₀ (fun v _ hv => by simp [hv, M.sum_O]) (by simp)]
  simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
  rfl

private theorem mulVec_transpose_ite {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι κ ℝ) (a : ι) : Xᵀ *ᵥ (fun a' => if a' = a then 1 else 0) = fun h => X a h := by
  funext h
  simp [mulVec, dotProduct]

private theorem pathTrans_mulVec_one (u : V) (h : M.path u → Fin m) :
    (M.pathTrans (M.path u) *ᵥ fun _ => 1) h = 1 := by
  set z : V → Fin m := fun v => if hv : v ∈ M.path u then h ⟨v, hv⟩ else h ⟨u, M.mem_path_self u⟩
  have hz : pathRestrict (M.path u) z = h := by
    funext ⟨v, hv⟩
    simp [z, pathRestrict, hv]
  rw [← hz, ← M.sum_transWeight_mul u z fun _ => 1]
  have := sum_filter_prod_kernel M.depth (fun v a y => M.T v (z v) ((M.parent v).map y) a)
    (fun v y => M.sum_T _ _ _) univ
    (fun v _ w hvw a b y => by simp only [M.map_parent_update hvw]) z
  simpa [transWeight] using this

private theorem forwardMatrix_apply (u : V) (a : M.path u → Fin n) (h : M.path u → Fin m) :
    M.forwardMatrix u a h = ∑ h₁, M.pathEmit (M.path u) a h₁ *
      (M.pathInit (M.path u) h₁ * M.pathTrans (M.path u) h₁ h) := by
  rw [forwardMatrix, Matrix.mul_apply]
  simp only [diagonal_mul]

private theorem forward_transpose_mulVec (u : V) (α : (M.path u → Fin n) → ℝ)
    (h₂ : M.path u → Fin m) : ((M.forwardMatrix u)ᵀ *ᵥ α) h₂ =
      ∑ h₁, M.pathInit (M.path u) h₁ * ((M.pathEmit (M.path u))ᵀ *ᵥ α) h₁ *
        M.pathTrans (M.path u) h₁ h₂ := by
  simp only [mulVec, dotProduct, transpose_apply, M.forwardMatrix_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private theorem backward_transpose_mulVec (u : V) (γ : (M.path u → Fin n) → ℝ)
    (h₂ : M.path u → Fin m) : ((M.backwardMatrix u)ᵀ *ᵥ γ) h₂ =
      (M.pathTrans (M.path u) *ᵥ ((M.pathEmit (M.path u))ᵀ *ᵥ γ)) h₂ := by
  simp only [backwardMatrix, mulVec, dotProduct, transpose_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- **Three-view form of the path moments.** For test functions `α`, `β`, `γ` of the path
observations at times `1`, `2`, `3`,
`E[α(x¹|_H) β(x²|_H) γ(x³|_H)] = ∑ₕ (Aᵀ α)(h) (O^Hᵀ β)(h) (Cᵀ γ)(h)` with
`A = forwardMatrix u` and `C = backwardMatrix u`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.1,
Corollary 1, and Appendix C.2, proof of Lemma 3. -/
theorem moment_obsLaw_threeView (u : V) (α β γ : (M.path u → Fin n) → ℝ) :
    moment M.obsLaw (fun x => α (pathRestrict (M.path u) x.1) * β (pathRestrict (M.path u) x.2.1) *
        γ (pathRestrict (M.path u) x.2.2)) =
      ∑ h, ((M.forwardMatrix u)ᵀ *ᵥ α) h * ((M.pathEmit (M.path u))ᵀ *ᵥ β) h *
        ((M.backwardMatrix u)ᵀ *ᵥ γ) h := by
  rw [M.sum_obsLaw_mul]
  simp only [M.forward_transpose_mulVec, M.backward_transpose_mulVec]
  have e : ∀ (g : (M.path u → Fin m) → ℝ) h₁,
      (M.pathTrans (M.path u) *ᵥ g) h₁ = ∑ h₂, M.pathTrans (M.path u) h₁ h₂ * g h₂ :=
    fun _ _ => rfl
  simp only [e, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₁ _ => ?_
  ring

/- **Path moments of the tree HMM (`P^{H,H}_{1,3}`).** On the root-to-`u` path `H`,
`P^{H,H}_{1,3} = A Cᵀ` with `A = forwardMatrix u` and `C = backwardMatrix u`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.2, proof of
Lemma 3. -/
theorem pathMoment13_obsLaw (u : V) :
    pathMoment13 M.obsLaw (M.path u) = M.forwardMatrix u * (M.backwardMatrix u)ᵀ := by
  ext a c
  have h := M.moment_obsLaw_threeView u (fun a' => if a' = a then 1 else 0) (fun _ => 1)
    (fun c' => if c' = c then 1 else 0)
  simp only [mulVec_transpose_ite, M.pathEmit_transpose_mulVec_one, mul_one] at h
  rw [pathMoment13, of_apply, h, Matrix.mul_apply]
  simp only [transpose_apply]

/- **Path moments of the tree HMM (`P^{H,H}_{1,2}`).** On the root-to-`u` path `H`,
`P^{H,H}_{1,2} = A (O^H)ᵀ` with `A = forwardMatrix u`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.2, proof of
Lemma 2. -/
theorem pathMoment12_obsLaw (u : V) :
    pathMoment12 M.obsLaw (M.path u) = M.forwardMatrix u * (M.pathEmit (M.path u))ᵀ := by
  ext a a'
  have h := M.moment_obsLaw_threeView u (fun a'' => if a'' = a then 1 else 0)
    (fun a'' => if a'' = a' then 1 else 0) (fun _ => 1)
  have h1 : (M.backwardMatrix u)ᵀ *ᵥ (fun _ => 1) = fun _ => 1 := by
    funext h₂
    rw [M.backward_transpose_mulVec, M.pathEmit_transpose_mulVec_one, M.pathTrans_mulVec_one]
  simp only [mulVec_transpose_ite, h1, mul_one] at h
  rw [pathMoment12, of_apply, h, Matrix.mul_apply]
  simp only [transpose_apply]

/- **Path moments of the tree HMM (`P^{u,H}_{2,3}`).** On the root-to-`u` path `H`,
`P^{u,H}_{2,3} = O₂ᵘ diag(π^H) Cᵀ` with `C = backwardMatrix u`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.2, proof of
Lemma 3. -/
theorem moment23_obsLaw (u : V) :
    moment23 M.obsLaw u (M.path u) =
      M.nodeEmitPath u * diagonal (M.pathStateLaw u) * (M.backwardMatrix u)ᵀ := by
  ext b c
  have h := M.moment_obsLaw_threeView u (fun _ => 1)
    (fun a => if a ⟨u, M.mem_path_self u⟩ = b then 1 else 0) (fun c' => if c' = c then 1 else 0)
  have h1 : (M.forwardMatrix u)ᵀ *ᵥ (fun _ => 1) = M.pathStateLaw u := by
    funext h₂
    rw [M.forward_transpose_mulVec, M.pathEmit_transpose_mulVec_one, pathStateLaw]
    simp only [mul_one]
  simp only [mulVec_transpose_ite, M.pathEmit_transpose_mulVec_node, h1, one_mul] at h
  rw [moment23, of_apply]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rw [Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, nodeEmitPath, of_apply]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    ring

/- **Path moments of the tree HMM (`P^{u,H}_{2,1}`).** On the root-to-`u` path `H`,
`P^{u,H}_{2,1} = O₂ᵘ Aᵀ` with `A = forwardMatrix u`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.2, proof of
Lemma 3. -/
theorem moment21_obsLaw (u : V) :
    moment21 M.obsLaw u (M.path u) = M.nodeEmitPath u * (M.forwardMatrix u)ᵀ := by
  ext b a
  have h := M.moment_obsLaw_threeView u (fun a' => if a' = a then 1 else 0)
    (fun a' => if a' ⟨u, M.mem_path_self u⟩ = b then 1 else 0) (fun _ => 1)
  have h1 : (M.backwardMatrix u)ᵀ *ᵥ (fun _ => 1) = fun _ => 1 := by
    funext h₂
    rw [M.backward_transpose_mulVec, M.pathEmit_transpose_mulVec_one, M.pathTrans_mulVec_one]
  simp only [mulVec_transpose_ite, M.pathEmit_transpose_mulVec_node, h1, mul_one] at h
  rw [moment21, of_apply]
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [moment]
    exact Finset.sum_congr rfl fun x _ => congrArg (M.obsLaw x * ·) (mul_comm _ _)
  · simp only [Matrix.mul_apply, transpose_apply, nodeEmitPath, of_apply]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    ring

/- **Path moments of the tree HMM (`P^{H,u}_{1,2}`).** On the root-to-`u` path `H`,
`P^{H,u}_{1,2} = A (O₂ᵘ)ᵀ` with `A = forwardMatrix u`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.2, proof of
Lemma 3. -/
theorem moment12_obsLaw (u : V) :
    moment12 M.obsLaw (M.path u) u = M.forwardMatrix u * (M.nodeEmitPath u)ᵀ := by
  ext a b
  have h := M.moment_obsLaw_threeView u (fun a' => if a' = a then 1 else 0)
    (fun a' => if a' ⟨u, M.mem_path_self u⟩ = b then 1 else 0) (fun _ => 1)
  have h1 : (M.backwardMatrix u)ᵀ *ᵥ (fun _ => 1) = fun _ => 1 := by
    funext h₂
    rw [M.backward_transpose_mulVec, M.pathEmit_transpose_mulVec_one, M.pathTrans_mulVec_one]
  simp only [mulVec_transpose_ite, M.pathEmit_transpose_mulVec_node, h1, mul_one] at h
  rw [moment12, of_apply]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · simp only [Matrix.mul_apply, transpose_apply, nodeEmitPath, of_apply]

/- **Path moments of the tree HMM (`P^{H,u,H}_{1,2,3}`).** On the root-to-`u` path `H`,
`P^{H,u,H}_{1,2,3} = ∑ₕ Aₕ ⊗ (O₂ᵘ)ₕ ⊗ Cₕ` with `A = forwardMatrix u` and
`C = backwardMatrix u`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.2, proof of
Lemma 3. -/
theorem moment123_obsLaw (u : V) :
    moment123 M.obsLaw (M.path u) u =
      tripleProduct (M.forwardMatrix u) (M.nodeEmitPath u) (M.backwardMatrix u) := by
  funext a b c
  have h := M.moment_obsLaw_threeView u (fun a' => if a' = a then 1 else 0)
    (fun a' => if a' ⟨u, M.mem_path_self u⟩ = b then 1 else 0)
    (fun c' => if c' = c then 1 else 0)
  simp only [mulVec_transpose_ite, M.pathEmit_transpose_mulVec_node] at h
  rw [moment123]
  exact h

/- **Invertibility of the projected joint matrices.** On the root-to-`u` path `H`, if the
path co-occurrence matrix `P^{H,H}_{1,2}` has rank `m^{|H|}` (Assumption 2) and every
`(Uᵛ)ᵀ Oᵛ` is invertible, then `(⊗ᵥ Uᵛ)ᵀ A` and `(⊗ᵥ Uᵛ)ᵀ C` are invertible, where
`A = forwardMatrix u` and `C = backwardMatrix u`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.2,
Lemma 2, and Appendix E.3, proof of Lemma 8. -/
theorem isUnit_det_projected (u : V) (U : V → Matrix (Fin n) (Fin m) ℝ)
    (hrank : (pathMoment12 M.obsLaw (M.path u)).rank = Fintype.card (M.path u → Fin m))
    (hU : ∀ v, IsUnit ((U v)ᵀ * M.O v).det) :
    IsUnit ((pathKron (M.path u) U)ᵀ * M.forwardMatrix u).det ∧
      IsUnit ((pathKron (M.path u) U)ᵀ * M.backwardMatrix u).det := by
  have hUO : (pathKron (M.path u) U)ᵀ * M.pathEmit (M.path u) =
      pathKron (M.path u) fun v => (U v)ᵀ * M.O v := by
    rw [pathKron_transpose, pathEmit, pathKron_mul_pathKron]
  have hK : IsUnit (pathKron (M.path u) fun v => (U v)ᵀ * M.O v).det :=
    isUnit_det_pathKron _ _ hU
  have hB : IsUnit (diagonal (M.pathInit (M.path u)) * M.pathTrans (M.path u)).det := by
    have h1 : (pathMoment12 M.obsLaw (M.path u)).rank ≤
        (diagonal (M.pathInit (M.path u)) * M.pathTrans (M.path u)).rank := by
      rw [M.pathMoment12_obsLaw, forwardMatrix]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    have h2 : (diagonal (M.pathInit (M.path u)) * M.pathTrans (M.path u)).rank =
        Fintype.card (M.path u → Fin m) :=
      le_antisymm (rank_le_card_width _) (by rw [← hrank]; exact h1)
    rw [← isUnit_iff_isUnit_det]
    exact mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr h2)
  have hT : IsUnit (M.pathTrans (M.path u)).det := by
    have h := hB
    rw [det_mul] at h
    exact isUnit_of_mul_isUnit_right h
  constructor
  · rw [forwardMatrix, ← Matrix.mul_assoc, hUO, det_mul]
    exact hK.mul hB
  · rw [backwardMatrix, ← Matrix.mul_assoc, hUO, det_mul, det_transpose]
    exact hK.mul hT

omit [DecidableEq V] in
private theorem nodeEmitPath_left (u : V) (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (h : M.path u → Fin m) :
    (X * M.nodeEmitPath u) i h = (X * M.O u) i (h ⟨u, M.mem_path_self u⟩) := by
  simp only [Matrix.mul_apply, nodeEmitPath, of_apply]

private theorem sum_node_fiber (u : V) (F : Fin m → ℝ) :
    ∑ h : M.path u → Fin m, F (h ⟨u, M.mem_path_self u⟩) * M.pathStateLaw u h =
      ∑ s, F s * M.nodeStateLaw u s := by
  rw [← Finset.sum_fiberwise univ (fun h : M.path u → Fin m => h ⟨u, M.mem_path_self u⟩)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [nodeStateLaw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [(mem_filter.mp hh).2]

/-- **Population symmetrized second moment (Lemma 8).** Let `u` be a node with root-to-`u`
path `H`, let `P^{H,H}_{1,2}` have rank `m^{|H|}` (Assumption 2), and let `Uᵛ` be node
projections with every `(Uᵛ)ᵀ Oᵛ` invertible. Then the symmetrized second moment of
Algorithm 1, built from the population moments with the projections `Uᵘ` and `⊗_{v ∈ H} Uᵛ`,
is `∑ᵢ πᵘᵢ θᵢ ⊗ θᵢ`, where `θᵢ` is the `i`-th column of `(Uᵘ)ᵀ Oᵘ` and
`πᵘ = nodeStateLaw u`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.3,
Lemma 8. -/
theorem symmetrizedPair_population (u : V) (U : V → Matrix (Fin n) (Fin m) ℝ)
    (hrank : (pathMoment12 M.obsLaw (M.path u)).rank = Fintype.card (M.path u → Fin m))
    (hU : ∀ v, IsUnit ((U v)ᵀ * M.O v).det) :
    symmetrizedPair (U u) (pathKron (M.path u) U)
        (symmetrizer1 (U u) (pathKron (M.path u) U) (moment23 M.obsLaw u (M.path u))
          (pathMoment13 M.obsLaw (M.path u))) (moment12 M.obsLaw (M.path u) u) =
      (U u)ᵀ * M.O u * diagonal (M.nodeStateLaw u) * ((U u)ᵀ * M.O u)ᵀ := by
  obtain ⟨hA, hC⟩ := M.isUnit_det_projected u U hrank hU
  rw [M.moment23_obsLaw, M.pathMoment13_obsLaw, M.moment12_obsLaw,
    symmetrizedPair_eq _ _ _ _ _ _ hA hC]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, M.nodeEmitPath_left]
  have e : ∀ h : M.path u → Fin m,
      ((U u)ᵀ * M.O u) i (h ⟨u, M.mem_path_self u⟩) * M.pathStateLaw u h *
        ((U u)ᵀ * M.O u) j (h ⟨u, M.mem_path_self u⟩) =
      (fun s => ((U u)ᵀ * M.O u) i s * ((U u)ᵀ * M.O u) j s) (h ⟨u, M.mem_path_self u⟩) *
        M.pathStateLaw u h := fun h => by
    beta_reduce
    ring
  rw [Finset.sum_congr rfl fun h _ => e h]
  refine (M.sum_node_fiber u fun s => ((U u)ᵀ * M.O u) i s * ((U u)ᵀ * M.O u) j s).trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Population symmetrized third moment (Lemma 8).** Let `u` be a node with root-to-`u`
path `H`, let `P^{H,H}_{1,2}` have rank `m^{|H|}` (Assumption 2), and let `Uᵛ` be node
projections with every `(Uᵛ)ᵀ Oᵛ` invertible. Then the symmetrized third moment of
Algorithm 1, built from the population moments with the projections `Uᵘ` and
`⊗_{v ∈ H} Uᵛ`, is `∑ᵢ πᵘᵢ θᵢ ⊗ θᵢ ⊗ θᵢ` with `θᵢ` the `i`-th column of
`(Uᵘ)ᵀ Oᵘ` and `πᵘ = nodeStateLaw u`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.3,
Lemma 8. -/
theorem symmetrizedTriple_population (u : V) (U : V → Matrix (Fin n) (Fin m) ℝ)
    (hrank : (pathMoment12 M.obsLaw (M.path u)).rank = Fintype.card (M.path u → Fin m))
    (hU : ∀ v, IsUnit ((U v)ᵀ * M.O v).det) :
    symmetrizedTriple (U u) (pathKron (M.path u) U)
        (symmetrizer1 (U u) (pathKron (M.path u) U) (moment23 M.obsLaw u (M.path u))
          (pathMoment13 M.obsLaw (M.path u)))
        (symmetrizer3 (U u) (pathKron (M.path u) U) (moment21 M.obsLaw u (M.path u))
          (pathMoment13 M.obsLaw (M.path u))ᵀ)
        (moment123 M.obsLaw (M.path u) u) =
      tripleProduct ((U u)ᵀ * M.O u * diagonal (M.nodeStateLaw u)) ((U u)ᵀ * M.O u)
        ((U u)ᵀ * M.O u) := by
  obtain ⟨hA, hC⟩ := M.isUnit_det_projected u U hrank hU
  rw [M.moment23_obsLaw, M.moment21_obsLaw, M.pathMoment13_obsLaw, M.moment123_obsLaw,
    transpose_mul, transpose_transpose, symmetrizedTriple_eq _ _ _ _ _ _ hA hC]
  funext a b c
  simp only [tripleProduct, mul_diagonal, M.nodeEmitPath_left]
  have e : ∀ h : M.path u → Fin m,
      ((U u)ᵀ * M.O u) a (h ⟨u, M.mem_path_self u⟩) * M.pathStateLaw u h *
        ((U u)ᵀ * M.O u) b (h ⟨u, M.mem_path_self u⟩) *
          ((U u)ᵀ * M.O u) c (h ⟨u, M.mem_path_self u⟩) =
      (fun s => ((U u)ᵀ * M.O u) a s * ((U u)ᵀ * M.O u) b s * ((U u)ᵀ * M.O u) c s)
        (h ⟨u, M.mem_path_self u⟩) * M.pathStateLaw u h := fun h => by
    beta_reduce
    ring
  rw [Finset.sum_congr rfl fun h _ => e h]
  refine (M.sum_node_fiber u fun s => ((U u)ᵀ * M.O u) a s * ((U u)ᵀ * M.O u) b s *
    ((U u)ᵀ * M.O u) c s).trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **First-state marginal of a node.** `∑ z, initWeight z * [z r = i]`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix A,
Algorithm 2, line 4. -/
def initLaw (r : V) (i : Fin m) : ℝ :=
  ∑ z, M.initWeight z * if z r = i then 1 else 0

/-- **Marginal of a node's states at times `2` and `1`.** Entry `(i, k)` is
`∑ z₁, ∑ z₂, initWeight z₁ * transWeight z₁ z₂ * [z₂ r = i] * [z₁ r = k]`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix A,
Algorithm 2, line 5. -/
def rootPairLaw (r : V) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i k => ∑ z₁, ∑ z₂, M.initWeight z₁ * M.transWeight z₁ z₂ *
    ((if z₂ r = i then 1 else 0) * (if z₁ r = k then 1 else 0))

/-- **Marginal of the first states of two nodes.** Entry `(i, j)` is
`∑ z, initWeight z * [z u = i] * [z w = j]`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix A,
Algorithm 2, line 8. -/
def initPairLaw (u w : V) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j => ∑ z, M.initWeight z * ((if z u = i then 1 else 0) * (if z w = j then 1 else 0))

/-- **Marginal behind a transition tensor.** Entry `(i, j, k)` is
`∑ z₁, ∑ z₂, initWeight z₁ * transWeight z₁ z₂ * [z₂ u = i] * [z₂ w = j] * [z₁ u = k]`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix A,
Algorithm 2, line 9. -/
def transTripleLaw (u w : V) : Fin m → Fin m → Fin m → ℝ :=
  fun i j k => ∑ z₁, ∑ z₂, M.initWeight z₁ * M.transWeight z₁ z₂ *
    ((if z₂ u = i then 1 else 0) * (if z₂ w = j then 1 else 0) * (if z₁ u = k then 1 else 0))

end TreeHMM

/-! ### Algorithms 1–3 and the norms of Theorem 2 -/

section Algorithms

variable {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq μ]

/-- **Euclidean norm bound.** `‖x‖ ≤ ε`, written `0 ≤ ε ∧ x ⬝ᵥ x ≤ ε²`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix B. -/
def IsVecNormLE (x : μ → ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ x ⬝ᵥ x ≤ ε ^ 2

/-- **Operator norm bound.** `‖A‖ ≤ ε` for the operator norm: `0 ≤ ε` and
`(A x) ⬝ᵥ (A x) ≤ ε² (x ⬝ᵥ x)` for every `x`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix B. -/
def IsOpNormLE (A : Matrix ι κ ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ x : κ → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ε ^ 2 * (x ⬝ᵥ x)

/-- **Tensor operator norm bound.** `‖T‖ ≤ ε` for the operator norm of a third-order tensor:
`0 ≤ ε` and `|∑ a, ∑ b, ∑ c, T a b c * x a * y b * z c| ≤ ε ‖x‖ ‖y‖ ‖z‖` for all `x`, `y`, `z`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix B. -/
def IsTensorOpNormLE {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (T : α → β → γ → ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ (x : α → ℝ) (y : β → ℝ) (z : γ → ℝ),
    |∑ a, ∑ b, ∑ c, T a b c * x a * y b * z c| ≤ ε * √(x ⬝ᵥ x) * √(y ⬝ᵥ y) * √(z ⬝ᵥ z)

/-- **Lower bound on a singular value.** `IsSingularLowerBound A k s`: there are `k`
orthonormal vectors (the columns of `E`, `Eᵀ E = 1`) such that
`s² (x ⬝ᵥ x) ≤ ‖A E x‖²` for every `x : Fin k → ℝ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix D,
Theorem 2 (the quantities `σ₁`, `σ₂`, `σ₃`). -/
def IsSingularLowerBound (A : Matrix ι κ ℝ) (k : ℕ) (s : ℝ) : Prop :=
  ∃ E : Matrix κ (Fin k) ℝ, Eᵀ * E = 1 ∧
    ∀ x : Fin k → ℝ, s ^ 2 * (x ⬝ᵥ x) ≤ (A *ᵥ (E *ᵥ x)) ⬝ᵥ (A *ᵥ (E *ᵥ x))

/-- **Top left singular vectors.** `IsTopLeftSingular P U`: `Uᵀ U = 1`, the columns of `U`
are eigenvectors of `P Pᵀ` with eigenvalues `s` (`P Pᵀ U = U diag(s)`), and every `x` with
`Uᵀ x = 0` has `x ⬝ᵥ (P Pᵀ x) ≤ sᵢ (x ⬝ᵥ x)` for every `i`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 3. -/
def IsTopLeftSingular (P : Matrix ν ν ℝ) (U : Matrix ν μ ℝ) : Prop :=
  Uᵀ * U = 1 ∧ ∃ s : μ → ℝ, P * Pᵀ * U = U * diagonal s ∧
    ∀ i, ∀ x : ν → ℝ, Uᵀ *ᵥ x = 0 → x ⬝ᵥ ((P * Pᵀ) *ᵥ x) ≤ s i * (x ⬝ᵥ x)

/-- **Whitening matrix of Algorithm 3.** `IsWhitening M₂ W`: `W = E diag((√dᵢ)⁻¹)` for a
matrix `E` with `Eᵀ E = 1` and a vector `d` with `M₂ = E diag(d) Eᵀ`; the entry `(√dᵢ)⁻¹` is
`0` when `dᵢ ≤ 0`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.4,
Algorithm 3, line 3. -/
def IsWhitening (M2 W : Matrix μ μ ℝ) : Prop :=
  ∃ E : Matrix μ μ ℝ, ∃ d : μ → ℝ, Eᵀ * E = 1 ∧ M2 = E * diagonal d * Eᵀ ∧
    W = E * diagonal fun i => (√(d i))⁻¹

/-- **Recovery step of Algorithm 3.** For a tensor routine `td` and the whitened tensor
`G = M₃(W, W, W)` with vectors `v̂ᵢ = td G i`, column `i` is `G(v̂ᵢ, v̂ᵢ, v̂ᵢ) (Wᵀ)⁻¹ v̂ᵢ`;
Mathlib's inverse of a singular matrix is `0`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.4,
Algorithm 3, lines 4–7. -/
noncomputable def decompose (td : (μ → μ → μ → ℝ) → μ → μ → ℝ) (W : Matrix μ μ ℝ)
    (M3 : μ → μ → μ → ℝ) : Matrix μ μ ℝ :=
  of fun a i => tensorEval (tensorApply M3 W W W) (td (tensorApply M3 W W W) i) *
    ((Wᵀ)⁻¹ *ᵥ td (tensorApply M3 W W W) i) a

/-- **Recovery guarantee of a tensor power routine.** `IsRobustDecomposer td c₀ C₀`: for every
`V` with `Vᵀ V = 1`, weights `λᵢ > 0`, and tensor `G` within operator norm `E` of
`∑ᵢ λᵢ Vᵢ ⊗ Vᵢ ⊗ Vᵢ` with `E ≤ c₀ λᵢ / card μ` for every `i`, there is a permutation `σ` with
`‖td G (σ i) - Vᵢ‖ ≤ C₀ E / λᵢ` for every `i`.

Source: A. Anandkumar, R. Ge, D. Hsu, S. M. Kakade and M. Telgarsky, *Tensor decompositions
for learning latent variable models*, J. Mach. Learn. Res. 15 (2014), Theorem 5.1, as used in
C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs
for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.4, proof of Lemma 11,
step 4. -/
def IsRobustDecomposer (td : (μ → μ → μ → ℝ) → μ → μ → ℝ) (c₀ C₀ : ℝ) : Prop :=
  ∀ (Vm : Matrix μ μ ℝ) (lam : μ → ℝ) (G : μ → μ → μ → ℝ) (E : ℝ), Vmᵀ * Vm = 1 →
    (∀ i, 0 < lam i) → (∀ i, E ≤ c₀ * lam i / Fintype.card μ) →
    IsTensorOpNormLE (fun a b c => G a b c - tripleProduct (Vm * diagonal lam) Vm Vm a b c) E →
    ∃ σ : Equiv.Perm μ, ∀ i, IsVecNormLE (fun a => td G (σ i) a - Vm a i) (C₀ * E / lam i)

/-- **Pseudo-inverse of Algorithm 2.** `(Aᵀ A)⁻¹ Aᵀ`; Mathlib's inverse of a singular
`Aᵀ A` is `0`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix A,
Algorithm 2. -/
noncomputable def leftPinv (A : Matrix ν μ ℝ) : Matrix μ ν ℝ :=
  (Aᵀ * A)⁻¹ * Aᵀ

end Algorithms

namespace TreeHMM

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)

/-- **Outputs of Algorithm 1.** `IsAlgorithmOneOutput M td p Ô` (only the tree of `M` is
used): there are matrices `Uᵛ` of top `m` left singular vectors of `P^{v,v}_{1,2}` under the
weight `p` such that, for every node `u` with root-to-`u` path `H`, some whitening `W` of the
symmetrized second moment `M₂ᵘ` (projections `Uᵘ` and `⊗_{v ∈ H} Uᵛ`) gives
`Ôᵘ = Uᵘ Θ̂ᵘ`, where `Θ̂ᵘ` is the recovery step of Algorithm 3 with routine `td` applied to the
symmetrized third moment `M₃ᵘ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, and Appendix E.4, Algorithm 3. -/
def IsAlgorithmOneOutput (td : (Fin m → Fin m → Fin m → ℝ) → Fin m → Fin m → ℝ)
    (p : ObsTriple V n → ℝ) (Ohat : V → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ U : V → Matrix (Fin n) (Fin m) ℝ, (∀ v, IsTopLeftSingular (nodeMoment12 p v) (U v)) ∧
    ∀ u, ∃ W : Matrix (Fin m) (Fin m) ℝ,
      IsWhitening (symmetrizedPair (U u) (pathKron (M.path u) U)
        (symmetrizer1 (U u) (pathKron (M.path u) U) (moment23 p u (M.path u))
          (pathMoment13 p (M.path u))) (moment12 p (M.path u) u)) W ∧
      Ohat u = U u * decompose td W (symmetrizedTriple (U u) (pathKron (M.path u) U)
        (symmetrizer1 (U u) (pathKron (M.path u) U) (moment23 p u (M.path u))
          (pathMoment13 p (M.path u)))
        (symmetrizer3 (U u) (pathKron (M.path u) U) (moment21 p u (M.path u))
          (pathMoment13 p (M.path u))ᵀ)
        (moment123 p (M.path u) u))

end TreeHMM

section AlgorithmTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ}

/-- **Root initial-law estimate of Algorithm 2.** `Ŵʳ = (Ôʳ)^† P̂ʳ₁`, where `P̂ʳ₁(b)` is the
weight of `x¹ᵣ = b` and `(Ôʳ)^† = leftPinv Ôʳ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix A,
Algorithm 2, line 4. -/
noncomputable def rootInitEstimate (p : ObsTriple V n → ℝ) (Ohat : Matrix (Fin n) (Fin m) ℝ)
    (r : V) : Fin m → ℝ :=
  leftPinv Ohat *ᵥ fun b => moment p fun x => if x.1 r = b then 1 else 0

/-- **Root pair estimate of Algorithm 2.** `Q̂ʳ = (Ôʳ)^† P̂^{r,r}_{2,1} ((Ôʳ)^†)ᵀ` with
`P̂^{r,r}_{2,1} = (P̂^{r,r}_{1,2})ᵀ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix A,
Algorithm 2, line 5. -/
noncomputable def rootPairEstimate (p : ObsTriple V n → ℝ) (Ohat : Matrix (Fin n) (Fin m) ℝ)
    (r : V) : Matrix (Fin m) (Fin m) ℝ :=
  leftPinv Ohat * (nodeMoment12 p r)ᵀ * (leftPinv Ohat)ᵀ

/-- **Initial pair estimate of Algorithm 2.** `Ŵᵘ = (Ôᵘ)^† P̂^{u,w}_{1,1} ((Ôʷ)^†)ᵀ`, where
`P̂^{u,w}_{1,1}(b, b')` is the weight of `x¹ᵤ = b` and `x¹_w = b'`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix A,
Algorithm 2, line 8. -/
noncomputable def initEstimate (p : ObsTriple V n → ℝ) (Ohat Ohat' : Matrix (Fin n) (Fin m) ℝ)
    (u w : V) : Matrix (Fin m) (Fin m) ℝ :=
  leftPinv Ohat * (of fun b b' => moment p fun x =>
    (if x.1 u = b then 1 else 0) * (if x.1 w = b' then 1 else 0)) * (leftPinv Ohat')ᵀ

/-- **Transition estimate of Algorithm 2.** `Q̂ᵘ = P̂^{u,w,u}_{2,2,1}(Lᵀ, L′ᵀ, Lᵀ)` with
`L = (Ôᵘ)^†` and `L′ = (Ôʷ)^†`, where `P̂^{u,w,u}_{2,2,1}(b, b', a)` is the weight of
`x²ᵤ = b`, `x²_w = b'` and `x¹ᵤ = a`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix A,
Algorithm 2, line 9. -/
noncomputable def transEstimate (p : ObsTriple V n → ℝ) (Ohat Ohat' : Matrix (Fin n) (Fin m) ℝ)
    (u w : V) : Fin m → Fin m → Fin m → ℝ :=
  tensorApply (fun b b' a => moment p fun x => (if x.2.1 u = b then 1 else 0) *
      (if x.2.1 w = b' then 1 else 0) * (if x.1 u = a then 1 else 0))
    (leftPinv Ohat)ᵀ (leftPinv Ohat')ᵀ (leftPinv Ohat)ᵀ

end AlgorithmTwo

end Domains.Biology.Omics.TreeHMMSpectral
