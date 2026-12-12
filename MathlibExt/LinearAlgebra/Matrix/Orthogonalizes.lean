/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
# Orthogonalizing positive definite matrices

A positive definite real matrix `Λ : Matrix ι ι ℝ` *orthogonalizes* two real subspaces `V₁` and
`V₂` of `ι → ℝ` when `v₁ᵀ Λ v₂ = 0` for all `v₁ ∈ V₁` and `v₂ ∈ V₂` (`Matrix.Orthogonalizes`): the
two subspaces are orthogonal for the inner product that `Λ` defines. For complementary subspaces
this holds exactly when `Λ = Aᵀ A + Bᵀ B` for matrices `A` and `B` whose null spaces are `V₂` and
`V₁` (`Matrix.orthogonalizes_iff`), and every such sum, for `A` and `B` with any numbers of rows,
is positive definite and orthogonalizes them (`Matrix.orthogonalizes_of_eq_add`). In particular,
for a real matrix `Φ` with null space `G`, a complement `Θ` of `G`, a positive definite `Δ` and a
matrix `B` with null space `Θ`, the matrix `Φᵀ Δ Φ + Bᵀ B` orthogonalizes `Θ` and `G`
(`Matrix.orthogonalizes_transpose_mul_mul_add`).

## Main definitions

* `Matrix.Orthogonalizes Λ V₁ V₂`: `Λ` is positive definite and `V₁`, `V₂` are `Λ`-orthogonal.

## Main results

* `Matrix.orthogonalizes_of_eq_add`: `Aᵀ A + Bᵀ B` orthogonalizes complementary subspaces that
  are the null spaces of `B` and `A`.
* `Matrix.orthogonalizes_iff`: a matrix orthogonalizes two complementary subspaces if and only if
  it is such a sum.
* `Matrix.orthogonalizes_transpose_mul_mul_add`: `Φᵀ Δ Φ + Bᵀ B` orthogonalizes a complement of
  the null space of `Φ` and that null space.

## Implementation notes

Petti, Martí-Gómez, Kinney, Zhou and McCandlish state the criterion for complementary subspaces
of a finite-dimensional real vector space and use it for the design matrix of sequence space, whose
null space is the space of gauge freedoms; here `Φ` is any real matrix. For the "only if"
direction, `Λ = Zᵀ Z` with `Z` the square root of `Λ` (Mathlib's `CFC.sqrt`, under
`open scoped MatrixOrder`), and `A = Z P₁`, `B = Z P₂`, where `P₁` and `P₂` are the projections
onto `V₁` along `V₂` and onto `V₂` along `V₁`.

## References

* S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over
  biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
  J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692): Definition 6 and
  Lemma 2 (Sect. 3.1), Claim 2 and the proof of Lemma 2 (Sect. A.1), and the proof of Theorem 1
  (Sect. 3.3).
-/

@[expose] public section

set_option autoImplicit false

open scoped MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Orthogonalizing matrices.** For real subspaces `V₁` and `V₂` of `ι → ℝ` and a matrix
`Λ : Matrix ι ι ℝ`, `Λ` is positive definite and $v_1^{\mathsf T} \Lambda v_2 = 0$ for all
$v_1 \in V_1$ and $v_2 \in V_2$.

Source: introduced here, for Definition 6 of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and
D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process
priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed
Central, PMC13128692), Sect. 3.1, which is stated there for complementary subspaces. -/
def Orthogonalizes (Λ : Matrix ι ι ℝ) (V₁ V₂ : Submodule ℝ (ι → ℝ)) : Prop :=
  Λ.PosDef ∧ ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, v₁ ⬝ᵥ Λ *ᵥ v₂ = 0

omit [DecidableEq ι] in
private theorem mulVec_dotProduct_mulVec {m : Type*} [Fintype m] (M : Matrix m ι ℝ)
    (u v : ι → ℝ) : (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ (Mᵀ * M) *ᵥ v := by
  rw [← mulVec_mulVec, dotProduct_mulVec u Mᵀ, vecMul_transpose]

omit [DecidableEq ι] in
private theorem exists_transpose_mul_self {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosSemidef) :
    ∃ Z : Matrix ι ι ℝ, Λ = Zᵀ * Z := by
  classical
  refine ⟨CFC.sqrt Λ, ?_⟩
  have h1 : CFC.sqrt Λ * CFC.sqrt Λ = Λ := CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg
  have h3 : (CFC.sqrt Λ)ᵀ = CFC.sqrt Λ := by
    have := (CFC.sqrt_nonneg Λ).isSelfAdjoint.star_eq
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  rw [h3, h1]

omit [DecidableEq ι] in
private theorem mulVec_eq_zero_of_posDef {Λ Z : Matrix ι ι ℝ} (hΛ : Λ.PosDef) (hZ : Λ = Zᵀ * Z)
    {v : ι → ℝ} (hv : Z *ᵥ v = 0) : v = 0 := by
  by_contra hne
  have h := (posDef_iff_dotProduct_mulVec.1 hΛ).2 hne
  rw [star_trivial, hZ, ← mulVec_dotProduct_mulVec, hv, dotProduct_zero] at h
  exact lt_irrefl 0 h

omit [DecidableEq ι] in
private theorem matrix_eq_of_dotProduct {M N : Matrix ι ι ℝ}
    (h : ∀ u v, u ⬝ᵥ M *ᵥ v = u ⬝ᵥ N *ᵥ v) : M = N := by
  classical
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec, dotProduct, Pi.single_apply] using this

/-- **Sums of Gram matrices orthogonalize.** For complementary real subspaces `V₁` and `V₂` of
`ι → ℝ` and real matrices `A` and `B` with `ι` columns whose null spaces are `V₂` and `V₁`, the
matrix $A^{\mathsf T} A + B^{\mathsf T} B$ is positive definite and orthogonalizes `V₁` and `V₂`.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Lemma 2, "if" direction
(Sect. 3.1), and its proof (Sect. A.1). -/
theorem orthogonalizes_of_eq_add {m n : Type*} [Fintype m] [Fintype n]
    {V₁ V₂ : Submodule ℝ (ι → ℝ)} (h : IsCompl V₁ V₂) (A : Matrix m ι ℝ) (B : Matrix n ι ℝ)
    (hA : LinearMap.ker (toLin' A) = V₂) (hB : LinearMap.ker (toLin' B) = V₁) :
    Orthogonalizes (Aᵀ * A + Bᵀ * B) V₁ V₂ := by
  have hAv : ∀ v, A *ᵥ v = 0 ↔ v ∈ V₂ := fun v => by
    rw [← hA, LinearMap.mem_ker, toLin'_apply]
  have hBv : ∀ v, B *ᵥ v = 0 ↔ v ∈ V₁ := fun v => by
    rw [← hB, LinearMap.mem_ker, toLin'_apply]
  have hform : ∀ u v, u ⬝ᵥ (Aᵀ * A + Bᵀ * B) *ᵥ v =
      (A *ᵥ u) ⬝ᵥ (A *ᵥ v) + (B *ᵥ u) ⬝ᵥ (B *ᵥ v) := fun u v => by
    rw [add_mulVec, dotProduct_add, mulVec_dotProduct_mulVec, mulVec_dotProduct_mulVec]
  refine ⟨posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩, fun v₁ hv₁ v₂ hv₂ => ?_⟩
  · simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_mul,
      transpose_transpose]
  · rw [star_trivial, hform]
    have h1 : 0 ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by simpa using dotProduct_star_self_nonneg (A *ᵥ x)
    have h2 : 0 ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by simpa using dotProduct_star_self_nonneg (B *ᵥ x)
    by_contra hle
    have hA0 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 := by linarith
    have hB0 : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = 0 := by linarith
    rw [dotProduct_self_eq_zero, hAv] at hA0
    rw [dotProduct_self_eq_zero, hBv] at hB0
    exact hx ((Submodule.disjoint_def.1 h.disjoint) x hB0 hA0)
  · rw [hform, (hAv v₂).2 hv₂, (hBv v₁).2 hv₁, dotProduct_zero, zero_dotProduct, add_zero]

/-- **Orthogonalizing matrices are sums of Gram matrices.** For complementary real subspaces `V₁`
and `V₂` of `ι → ℝ` and a matrix `Λ : Matrix ι ι ℝ`, `Λ` orthogonalizes `V₁` and `V₂` if and only if
$\Lambda = A^{\mathsf T} A + B^{\mathsf T} B$ for some matrices `A, B : Matrix ι ι ℝ` whose null
spaces are `V₂` and `V₁`.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Lemma 2 (Sect. 3.1), and
its proof (Sect. A.1). -/
theorem orthogonalizes_iff {V₁ V₂ : Submodule ℝ (ι → ℝ)} (h : IsCompl V₁ V₂)
    (Λ : Matrix ι ι ℝ) : Orthogonalizes Λ V₁ V₂ ↔ ∃ A B : Matrix ι ι ℝ,
      Λ = Aᵀ * A + Bᵀ * B ∧ LinearMap.ker (toLin' A) = V₂ ∧ LinearMap.ker (toLin' B) = V₁ := by
  constructor
  · rintro ⟨hΛ, horth⟩
    obtain ⟨Z, hZ⟩ := exists_transpose_mul_self hΛ.posSemidef
    set P₁ : Matrix ι ι ℝ := LinearMap.toMatrix' (V₁.projection V₂ h) with hP₁
    set P₂ : Matrix ι ι ℝ := LinearMap.toMatrix' (V₂.projection V₁ h.symm) with hP₂
    have hP₁mem : ∀ v, P₁ *ᵥ v ∈ V₁ := fun v => by
      rw [hP₁, LinearMap.toMatrix'_mulVec]; exact Submodule.projection_apply_mem h v
    have hP₂mem : ∀ v, P₂ *ᵥ v ∈ V₂ := fun v => by
      rw [hP₂, LinearMap.toMatrix'_mulVec]; exact Submodule.projection_apply_mem h.symm v
    have hsum : ∀ v, P₁ *ᵥ v + P₂ *ᵥ v = v := fun v => by
      rw [hP₁, hP₂, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      exact Submodule.projection_add_projection_eq_self h v
    have hker₁ : ∀ v, P₁ *ᵥ v = 0 ↔ v ∈ V₂ := fun v => by
      rw [hP₁, LinearMap.toMatrix'_mulVec, Submodule.projection_apply_eq_zero_iff]
    have hker₂ : ∀ v, P₂ *ᵥ v = 0 ↔ v ∈ V₁ := fun v => by
      rw [hP₂, LinearMap.toMatrix'_mulVec, Submodule.projection_apply_eq_zero_iff]
    have hΛs : Λ.IsSymm := hΛ.isHermitian.isSymm
    refine ⟨Z * P₁, Z * P₂, ?_, ?_, ?_⟩
    · apply matrix_eq_of_dotProduct
      intro u v
      rw [add_mulVec, dotProduct_add, ← mulVec_dotProduct_mulVec, ← mulVec_dotProduct_mulVec,
        ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        mulVec_dotProduct_mulVec, mulVec_dotProduct_mulVec, ← hZ]
      conv_lhs => rw [← hsum u, ← hsum v]
      rw [add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add,
        horth _ (hP₁mem u) _ (hP₂mem v), hΛs.dotProduct_mulVec_comm (x := P₂ *ᵥ u),
        horth _ (hP₁mem v) _ (hP₂mem u)]
      ring
    · ext v
      rw [LinearMap.mem_ker, toLin'_apply, ← mulVec_mulVec]
      constructor
      · intro hv; exact (hker₁ v).1 (mulVec_eq_zero_of_posDef hΛ hZ hv)
      · intro hv; rw [(hker₁ v).2 hv, mulVec_zero]
    · ext v
      rw [LinearMap.mem_ker, toLin'_apply, ← mulVec_mulVec]
      constructor
      · intro hv; exact (hker₂ v).1 (mulVec_eq_zero_of_posDef hΛ hZ hv)
      · intro hv; rw [(hker₂ v).2 hv, mulVec_zero]
  · rintro ⟨A, B, rfl, hA, hB⟩
    exact orthogonalizes_of_eq_add h A B hA hB

/-- **A congruence plus a Gram matrix orthogonalizes.** For a real matrix `Φ : Matrix σ ι ℝ` with
null space `G`, a complement `Θ` of `G` in `ι → ℝ`, a positive definite matrix
`Δ : Matrix σ σ ℝ` and a real matrix `B` with `ι` columns and null space `Θ`, the matrix
$\Phi^{\mathsf T} \Delta \Phi + B^{\mathsf T} B$ orthogonalizes `Θ` and `G`; in particular it is
positive definite.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Claim 2 (Sect. A.1) with
Lemma 2 (Sect. 3.1), as the proof of Theorem 1 combines them (Sect. 3.3), for the design matrix of
sequence space. -/
theorem orthogonalizes_transpose_mul_mul_add {σ : Type*} [Fintype σ] {Φ : Matrix σ ι ℝ}
    {Θ : Submodule ℝ (ι → ℝ)} (hΘ : IsCompl Θ (LinearMap.ker (toLin' Φ))) {Δ : Matrix σ σ ℝ}
    (hΔ : Δ.PosDef) {m : Type*} [Fintype m] (B : Matrix m ι ℝ)
    (hB : LinearMap.ker (toLin' B) = Θ) :
    Orthogonalizes (Φᵀ * Δ * Φ + Bᵀ * B) Θ (LinearMap.ker (toLin' Φ)) := by
  classical
  obtain ⟨Z, hZ⟩ := exists_transpose_mul_self hΔ.posSemidef
  have hkerZΦ : LinearMap.ker (toLin' (Z * Φ)) = LinearMap.ker (toLin' Φ) := by
    ext v
    simp only [LinearMap.mem_ker, toLin'_apply, ← mulVec_mulVec]
    exact ⟨fun h => mulVec_eq_zero_of_posDef hΔ hZ h, fun h => by rw [h, mulVec_zero]⟩
  have hΛeq : Φᵀ * Δ * Φ + Bᵀ * B = (Z * Φ)ᵀ * (Z * Φ) + Bᵀ * B := by
    rw [hZ, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hΛeq]
  exact orthogonalizes_of_eq_add hΘ (Z * Φ) B hkerZΦ hB

end Matrix
