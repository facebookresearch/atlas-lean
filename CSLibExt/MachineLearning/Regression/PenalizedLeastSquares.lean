/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquares
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
# Penalized least squares and orthogonalizing regularizers

For a real matrix `M : Matrix ν ι ℝ`, data `y : ν → ℝ`, a positive definite matrix
`Λ : Matrix ι ι ℝ` and `β > 0`, the penalized least-squares objective
`‖y - M w‖² + β wᵀ Λ w` has the unique minimizer `(Mᵀ M + β Λ)⁻¹ Mᵀ y`
(`penalizedEstimate`, `penalizedObjective_penalizedEstimate_lt`). With `Λ = 1` and rows indexed by
`Fin m`, the objective and the estimate are `ridge` and `ridgeEstimate`
(`penalizedObjective_one`, `penalizedEstimate_one`).

A positive definite `Λ` *orthogonalizes* two complementary subspaces `V₁` and `V₂` when
`v₁ᵀ Λ v₂ = 0` for all `v₁ ∈ V₁` and `v₂ ∈ V₂` (`Orthogonalizes`). This holds exactly when
`Λ = Aᵀ A + Bᵀ B` for matrices `A` and `B` whose null spaces are `V₂` and `V₁`
(`orthogonalizes_iff`, `orthogonalizes_of_eq_add`).

Let `Φ : Matrix σ ι ℝ` have null space `G`, and let `Θ` be a complement of `G`. For indices
`X : ν → σ`, the rows of `Φ` at `X` form the matrix `Φ.submatrix X id`. A `Λ` that orthogonalizes
`Θ` and `G` puts every penalized estimate for these rows in `Θ`
(`penalizedEstimate_mem_of_orthogonalizes`). If moreover `Φ` is onto, `Δ` is positive
definite and `Λ = Φᵀ Δ Φ + Bᵀ B` with `B` of null space `Θ`, then `Φ` maps the penalized estimate
for the rows of `Φ` at `X` with penalty `Λ` to the penalized estimate for the rows of the identity
matrix at `X` with penalty `Δ` (`mulVec_penalizedEstimate_of_eq_add`). With `Δ = K⁻¹` for a
positive definite `K`, that estimate is `K_{*X} (K_{XX} + β I)⁻¹ y`, where `K_{*X}` and `K_{XX}`
are the columns of `K` at `X` and its rows and columns at `X`
(`penalizedEstimate_submatrix_one_inv`).

## Main definitions

* `penalizedObjective M y Λ β w`: the objective `‖y - M w‖² + β wᵀ Λ w`.
* `penalizedEstimate M y Λ β`: the vector `(Mᵀ M + β Λ)⁻¹ Mᵀ y`.
* `Orthogonalizes Λ V₁ V₂`: `Λ` is positive definite and `V₁`, `V₂` are `Λ`-orthogonal.

## Main results

* `penalizedObjective_penalizedEstimate_lt`: the penalized estimate is the unique
  minimizer of the objective.
* `orthogonalizes_iff`: the criterion `Λ = Aᵀ A + Bᵀ B`, with
  `orthogonalizes_of_eq_add` for matrices `A` and `B` with any numbers of rows.
* `penalizedEstimate_mem_of_orthogonalizes`: an orthogonalizing `Λ` keeps the estimate in
  the complement.
* `mulVec_penalizedEstimate_of_eq_add`: the estimates in weight space and in function
  space correspond.
* `penalizedEstimate_submatrix_one_inv`: the estimate in function space with penalty `K⁻¹`
  is the kernel formula `K_{*X} (K_{XX} + β I)⁻¹ y`.

## Implementation notes

The statements follow Petti, Martí-Gómez, Kinney, Zhou and McCandlish, who state them for the
design matrix of sequence space, whose null space is the space of gauge freedoms, and for
training sequences; here `Φ` is any real matrix and `X` any family of indices, repetitions
allowed. Their Definition 3 defines the penalized estimate as the minimizer of the objective;
here it is the closed form, and `penalizedObjective_penalizedEstimate_lt` shows that it is
the unique minimizer. The square root of a positive semidefinite matrix is Mathlib's `CFC.sqrt`,
under `open scoped MatrixOrder`.

## References

* S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning
  functions over biological sequence space: relating Gaussian process priors, regularization, and
  gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692):
  Definitions 3 and 6 (Sects. 2.2 and 3.1), Lemmas 1, 2 and 5 (Sects. 3.1 and 3.2), and Claim 2
  and the proof of Lemma 2 (Sect. A.1).
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped MatrixOrder

namespace Cslib.MachineLearning.LeastSquares

variable {ι ν σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]

omit [DecidableEq ι] in
/-- **Penalized least-squares objective.** For a real matrix `M : Matrix ν ι ℝ`, a vector
`y : ν → ℝ`, a matrix `Λ : Matrix ι ι ℝ`, a real number `β` and a vector `w : ι → ℝ`, the value
`‖y - M w‖² + β wᵀ Λ w`, where `‖·‖` is the Euclidean norm.

Source: introduced here, for the objective of Definition 3 of S. Petti, C. Martí-Gómez, J. B.
Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space:
relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026),
article 78 (read at PubMed Central, PMC13128692), Sect. 2.2, which is stated there for the rows of
the sequence design matrix at the training sequences and a positive definite `Λ`. -/
def penalizedObjective (M : Matrix ν ι ℝ) (y : ν → ℝ) (Λ : Matrix ι ι ℝ) (β : ℝ)
    (w : ι → ℝ) : ℝ :=
  (y - M *ᵥ w) ⬝ᵥ (y - M *ᵥ w) + β * (w ⬝ᵥ Λ *ᵥ w)

/-- **Penalized least-squares estimate.** For a real matrix `M : Matrix ν ι ℝ`, a vector
`y : ν → ℝ`, a matrix `Λ : Matrix ι ι ℝ` and a real number `β`, the vector `(Mᵀ M + β Λ)⁻¹ Mᵀ y`,
with Mathlib's inverse, which is `0` for a singular matrix.

Source: introduced here, for the estimate `w_OPT(Λ, β)` of Definition 3 of S. Petti, C. Martí-Gómez,
J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space:
relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026),
article 78 (read at PubMed Central, PMC13128692), Sect. 2.2, which is defined there as the minimizer
of the objective, for a positive definite `Λ`. -/
noncomputable def penalizedEstimate (M : Matrix ν ι ℝ) (y : ν → ℝ) (Λ : Matrix ι ι ℝ) (β : ℝ) :
    ι → ℝ :=
  (Mᵀ * M + β • Λ)⁻¹ *ᵥ (Mᵀ *ᵥ y)

omit [DecidableEq ι] [Fintype ν] in
/-- **Orthogonalizing matrices.** For real subspaces `V₁` and `V₂` of `ι → ℝ` and a matrix
`Λ : Matrix ι ι ℝ`, `Λ` is positive definite and `v₁ᵀ Λ v₂ = 0` for all `v₁ ∈ V₁` and `v₂ ∈ V₂`.

Source: introduced here, for Definition 6 of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D.
M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process
priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed
Central, PMC13128692), Sect. 3.1, which is stated there for complementary subspaces. -/
def Orthogonalizes (Λ : Matrix ι ι ℝ) (V₁ V₂ : Submodule ℝ (ι → ℝ)) : Prop :=
  Λ.PosDef ∧ ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, v₁ ⬝ᵥ Λ *ᵥ v₂ = 0

omit [Fintype ι] [DecidableEq ι] [Fintype ν] in
private theorem transpose_eq_of_posDef {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef) : Λᵀ = Λ := by
  have h := hΛ.isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at h

omit [Fintype ι] [DecidableEq ι] in
private theorem posDef_normal {M : Matrix ν ι ℝ} {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef) {β : ℝ}
    (hβ : 0 < β) : (Mᵀ * M + β • Λ).PosDef := by
  have h1 : (Mᵀ * M).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  rw [add_comm]
  exact (hΛ.smul hβ).add_posSemidef h1

omit [DecidableEq ι] [Fintype ν] in
private theorem dotProduct_mulVec_comm {H : Matrix ι ι ℝ} (hH : Hᵀ = H) (u v : ι → ℝ) :
    u ⬝ᵥ H *ᵥ v = v ⬝ᵥ H *ᵥ u := by
  calc u ⬝ᵥ H *ᵥ v = (u ᵥ* H) ⬝ᵥ v := dotProduct_mulVec _ _ _
    _ = (H *ᵥ u) ⬝ᵥ v := by rw [← vecMul_transpose, hH]
    _ = v ⬝ᵥ H *ᵥ u := dotProduct_comm _ _

omit [DecidableEq ι] in
private theorem mulVec_dotProduct_mulVec (M : Matrix ν ι ℝ) (u v : ι → ℝ) :
    (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ (Mᵀ * M) *ᵥ v := by
  rw [← mulVec_mulVec, dotProduct_mulVec u Mᵀ, vecMul_transpose]

omit [DecidableEq ι] in
private theorem penalizedObjective_eq (M : Matrix ν ι ℝ) (y : ν → ℝ) (Λ : Matrix ι ι ℝ) (β : ℝ)
    (w : ι → ℝ) : penalizedObjective M y Λ β w =
      y ⬝ᵥ y - 2 * (w ⬝ᵥ Mᵀ *ᵥ y) + w ⬝ᵥ (Mᵀ * M + β • Λ) *ᵥ w := by
  have h1 : w ⬝ᵥ Mᵀ *ᵥ y = (M *ᵥ w) ⬝ᵥ y := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have h2 : (M *ᵥ w) ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (Mᵀ * M) *ᵥ w := mulVec_dotProduct_mulVec M w w
  unfold penalizedObjective
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, ← h2, h1]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y (M *ᵥ w)]
  ring

private theorem penalizedObjective_eq_add {M : Matrix ν ι ℝ} {y : ν → ℝ} {Λ : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) {β : ℝ} (hβ : 0 < β) (w : ι → ℝ) :
    penalizedObjective M y Λ β w = penalizedObjective M y Λ β (penalizedEstimate M y Λ β) +
      (w - penalizedEstimate M y Λ β) ⬝ᵥ (Mᵀ * M + β • Λ) *ᵥ (w - penalizedEstimate M y Λ β) := by
  set H := Mᵀ * M + β • Λ with hHdef
  set w₀ := penalizedEstimate M y Λ β with hw₀
  have hHpd : H.PosDef := posDef_normal hΛ hβ
  have hHt : Hᵀ = H := transpose_eq_of_posDef hHpd
  have hHw : H *ᵥ w₀ = Mᵀ *ᵥ y := by
    rw [hw₀, penalizedEstimate, mulVec_mulVec, ← hHdef,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det H).mp hHpd.isUnit), one_mulVec]
  rw [penalizedObjective_eq, penalizedObjective_eq, ← hHw]
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub]
  rw [dotProduct_mulVec_comm hHt w₀ w]
  ring

/-- **The penalized estimate is the unique minimizer.** For a real matrix `M : Matrix ν ι ℝ`, a
vector `y : ν → ℝ`, a positive definite matrix `Λ : Matrix ι ι ℝ` and `β > 0`, the penalized
estimate `w* = (Mᵀ M + β Λ)⁻¹ Mᵀ y` gives the objective `‖y - M w‖² + β wᵀ Λ w` a strictly smaller
value than every other vector `w`: it is the unique minimizer of the objective.

Source: derived here, for the estimate `w_OPT(Λ, β)` of Definition 3 of S. Petti, C. Martí-Gómez, J.
B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space:
relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026),
article 78 (read at PubMed Central, PMC13128692), Sect. 2.2; its Eq. (4) and Lemma 3 (Sect. 3.2)
give this closed form for `Λ = W⁻¹` and `β = σ_n²`. -/
theorem penalizedObjective_penalizedEstimate_lt {M : Matrix ν ι ℝ} {y : ν → ℝ} {Λ : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) {β : ℝ} (hβ : 0 < β) {w : ι → ℝ} (hw : w ≠ penalizedEstimate M y Λ β) :
    penalizedObjective M y Λ β (penalizedEstimate M y Λ β) < penalizedObjective M y Λ β w := by
  rw [penalizedObjective_eq_add hΛ hβ w]
  have h := (posDef_normal (M := M) hΛ hβ).dotProduct_mulVec_pos (sub_ne_zero.2 hw)
  simp only [star_trivial] at h
  linarith

theorem penalizedObjective_penalizedEstimate_le {M : Matrix ν ι ℝ} {y : ν → ℝ} {Λ : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) {β : ℝ} (hβ : 0 < β) (w : ι → ℝ) :
    penalizedObjective M y Λ β (penalizedEstimate M y Λ β) ≤ penalizedObjective M y Λ β w := by
  by_cases hw : w = penalizedEstimate M y Λ β
  · rw [hw]
  · exact (penalizedObjective_penalizedEstimate_lt hΛ hβ hw).le

theorem eq_penalizedEstimate_of_le {M : Matrix ν ι ℝ} {y : ν → ℝ} {Λ : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) {β : ℝ} (hβ : 0 < β) {w : ι → ℝ}
    (hw : ∀ v, penalizedObjective M y Λ β w ≤ penalizedObjective M y Λ β v) :
    w = penalizedEstimate M y Λ β := by
  by_contra hne
  exact absurd (hw (penalizedEstimate M y Λ β))
    (not_le.2 (penalizedObjective_penalizedEstimate_lt hΛ hβ hne))

omit [Fintype ν] in
/-- **Sums of Gram matrices orthogonalize.** For complementary real subspaces `V₁` and `V₂` of
`ι → ℝ` and real matrices `A` and `B` with `ι` columns whose null spaces are `V₂` and `V₁`, the
matrix `Aᵀ A + Bᵀ B` is positive definite and orthogonalizes `V₁` and `V₂`.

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

omit [DecidableEq ι] [Fintype ν] in
private theorem exists_transpose_mul_self {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosSemidef) :
    ∃ Z : Matrix ι ι ℝ, Λ = Zᵀ * Z := by
  classical
  refine ⟨CFC.sqrt Λ, ?_⟩
  have h1 : CFC.sqrt Λ * CFC.sqrt Λ = Λ := CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg
  have h3 : (CFC.sqrt Λ)ᵀ = CFC.sqrt Λ := by
    have := (CFC.sqrt_nonneg Λ).isSelfAdjoint.star_eq
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  rw [h3, h1]

omit [DecidableEq ι] [Fintype ν] in
private theorem mulVec_eq_zero_of_posDef {Λ Z : Matrix ι ι ℝ} (hΛ : Λ.PosDef) (hZ : Λ = Zᵀ * Z)
    {v : ι → ℝ} (hv : Z *ᵥ v = 0) : v = 0 := by
  by_contra hne
  have h := (posDef_iff_dotProduct_mulVec.1 hΛ).2 hne
  rw [star_trivial, hZ, ← mulVec_dotProduct_mulVec, hv, dotProduct_zero] at h
  exact lt_irrefl 0 h

omit [DecidableEq ι] [Fintype ν] in
private theorem matrix_eq_of_dotProduct {M N : Matrix ι ι ℝ}
    (h : ∀ u v, u ⬝ᵥ M *ᵥ v = u ⬝ᵥ N *ᵥ v) : M = N := by
  classical
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec, dotProduct, Pi.single_apply] using this

omit [Fintype ν] in
/-- **Orthogonalizing matrices are sums of Gram matrices.** For complementary real subspaces `V₁`
and `V₂` of `ι → ℝ` and a matrix `Λ : Matrix ι ι ℝ`, `Λ` orthogonalizes `V₁` and `V₂` if and only if
`Λ = Aᵀ A + Bᵀ B` for some matrices `A, B : Matrix ι ι ℝ` whose null spaces are `V₂` and `V₁`.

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
    have hΛt : Λᵀ = Λ := transpose_eq_of_posDef hΛ
    refine ⟨Z * P₁, Z * P₂, ?_, ?_, ?_⟩
    · apply matrix_eq_of_dotProduct
      intro u v
      rw [add_mulVec, dotProduct_add, ← mulVec_dotProduct_mulVec, ← mulVec_dotProduct_mulVec,
        ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        mulVec_dotProduct_mulVec, mulVec_dotProduct_mulVec, ← hZ]
      conv_lhs => rw [← hsum u, ← hsum v]
      rw [add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add,
        horth _ (hP₁mem u) _ (hP₂mem v), dotProduct_mulVec_comm hΛt (P₂ *ᵥ u),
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

omit [Fintype ν] in
private theorem submatrix_id_mulVec {κ : Type*} [Fintype κ] (Φ : Matrix σ κ ℝ) (X : ν → σ)
    (w : κ → ℝ) :
    Φ.submatrix X id *ᵥ w = (Φ *ᵥ w) ∘ X := by
  ext i
  simp [mulVec, dotProduct]

omit [Fintype ν] in
private theorem submatrix_one_mulVec [Fintype σ] [DecidableEq σ] (X : ν → σ) (f : σ → ℝ) :
    ((1 : Matrix σ σ ℝ).submatrix X id) *ᵥ f = f ∘ X := by
  rw [submatrix_id_mulVec, one_mulVec]

omit [DecidableEq ι] [Fintype ν] in
private theorem dotProduct_add_mulVec_add {Λ : Matrix ι ι ℝ} (hΛt : Λᵀ = Λ) (θ g : ι → ℝ) :
    (θ + g) ⬝ᵥ Λ *ᵥ (θ + g) = θ ⬝ᵥ Λ *ᵥ θ + 2 * (θ ⬝ᵥ Λ *ᵥ g) + g ⬝ᵥ Λ *ᵥ g := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_mulVec_comm hΛt g θ]
  ring

/-- **Orthogonalizing matrices keep the estimate in the complement.** For a real matrix
`Φ : Matrix σ ι ℝ` with null space `G`, a complement `Θ` of `G` in `ι → ℝ` and a matrix
`Λ : Matrix ι ι ℝ` that orthogonalizes `Θ` and `G`, for all indices `X : ν → σ`, data `y : ν → ℝ`
and `β > 0` the penalized estimate for the rows of `Φ` at `X`, with penalty `Λ`, lies in `Θ`.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Lemma 1 (Sect. 3.1),
which is stated there for the design matrix of sequence space and training sequences. -/
theorem penalizedEstimate_mem_of_orthogonalizes {Φ : Matrix σ ι ℝ} {Θ : Submodule ℝ (ι → ℝ)}
    (hΘ : IsCompl Θ (LinearMap.ker (toLin' Φ))) {Λ : Matrix ι ι ℝ}
    (hΛ : Orthogonalizes Λ Θ (LinearMap.ker (toLin' Φ))) (X : ν → σ) (y : ν → ℝ) {β : ℝ}
    (hβ : 0 < β) : penalizedEstimate (Φ.submatrix X id) y Λ β ∈ Θ := by
  classical
  set w₀ := penalizedEstimate (Φ.submatrix X id) y Λ β with hw₀
  obtain ⟨θ, hθ, g, hg, hθg⟩ := Submodule.mem_sup.1 (hΘ.sup_eq_top ▸ Submodule.mem_top (x := w₀))
  have hΦg : Φ *ᵥ g = 0 := by rwa [LinearMap.mem_ker, toLin'_apply] at hg
  have hXg : Φ.submatrix X id *ᵥ g = 0 := by
    ext i
    have := congrFun hΦg (X i)
    simpa [mulVec, dotProduct] using this
  have hΛt : Λᵀ = Λ := transpose_eq_of_posDef hΛ.1
  have hgg : 0 ≤ g ⬝ᵥ Λ *ᵥ g := by
    simpa using hΛ.1.posSemidef.dotProduct_mulVec_nonneg g
  have hle : penalizedObjective (Φ.submatrix X id) y Λ β θ ≤
      penalizedObjective (Φ.submatrix X id) y Λ β w₀ := by
    rw [← hθg]
    unfold penalizedObjective
    rw [mulVec_add, hXg, add_zero, dotProduct_add_mulVec_add hΛt, hΛ.2 θ hθ g hg]
    nlinarith
  by_contra hmem
  have hne : θ ≠ w₀ := fun h => hmem (h ▸ hθ)
  exact absurd hle (not_le.2 (penalizedObjective_penalizedEstimate_lt hΛ.1 hβ hne))

omit [Fintype ν] in
/-- **A prior part and a gauge part give an orthogonalizing matrix.** For a real matrix
`Φ : Matrix σ ι ℝ` with null space `G`, a complement `Θ` of `G` in `ι → ℝ`, a positive definite
matrix `Δ : Matrix σ σ ℝ` and a real matrix `B` with `ι` columns and null space `Θ`, the matrix
`Φᵀ Δ Φ + Bᵀ B` orthogonalizes `Θ` and `G`; in particular it is positive definite.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Claim 2 (Sect. A.1) with
Lemma 2 (Sect. 3.1), as the proof of Theorem 1 combines them (Sect. 3.3), for the design matrix of
sequence space. -/
theorem orthogonalizes_transpose_mul_mul_add [Fintype σ] {Φ : Matrix σ ι ℝ}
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

/-- **Estimates in weight space and in function space.** Let `Φ : Matrix σ ι ℝ` be a real matrix
that maps `ι → ℝ` onto `σ → ℝ`, with null space `G`; let `Θ` be a complement of `G`, `Δ` a positive
definite matrix on `σ` and `B` a real matrix with `ι` columns and null space `Θ`. Then for all
indices `X : ν → σ`, data `y : ν → ℝ` and `β > 0`, `Φ` maps the penalized estimate for the rows of
`Φ` at `X`, with penalty `Φᵀ Δ Φ + Bᵀ B`, to the penalized estimate for the rows of the identity
matrix at `X`, with penalty `Δ`: the minimizer of `‖y - f ∘ X‖² + β fᵀ Δ f` over `f : σ → ℝ`.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Lemma 5 (Sect. 3.2),
with Claim 2 (Sect. A.1), which are stated there for the design matrix of sequence space and
training sequences. -/
theorem mulVec_penalizedEstimate_of_eq_add [Fintype σ] [DecidableEq σ] {Φ : Matrix σ ι ℝ}
    (hΦ : Function.Surjective (toLin' Φ)) {Θ : Submodule ℝ (ι → ℝ)}
    (hΘ : IsCompl Θ (LinearMap.ker (toLin' Φ))) {Δ : Matrix σ σ ℝ} (hΔ : Δ.PosDef)
    {m : Type*} [Fintype m] (B : Matrix m ι ℝ) (hB : LinearMap.ker (toLin' B) = Θ)
    (X : ν → σ) (y : ν → ℝ) {β : ℝ} (hβ : 0 < β) :
    Φ *ᵥ penalizedEstimate (Φ.submatrix X id) y (Φᵀ * Δ * Φ + Bᵀ * B) β =
      penalizedEstimate ((1 : Matrix σ σ ℝ).submatrix X id) y Δ β := by
  classical
  have horth := orthogonalizes_transpose_mul_mul_add hΘ hΔ B hB
  set Λ := Φᵀ * Δ * Φ + Bᵀ * B with hΛ
  set w₀ := penalizedEstimate (Φ.submatrix X id) y Λ β with hw₀
  have hw₀mem : w₀ ∈ Θ := penalizedEstimate_mem_of_orthogonalizes hΘ horth X y hβ
  -- On `Θ`, the penalty is the function-space penalty of the image.
  have hpen : ∀ θ ∈ Θ, θ ⬝ᵥ Λ *ᵥ θ = (Φ *ᵥ θ) ⬝ᵥ Δ *ᵥ (Φ *ᵥ θ) := by
    intro θ hθ
    have hBθ : B *ᵥ θ = 0 := by
      rw [← hB, LinearMap.mem_ker, toLin'_apply] at hθ; exact hθ
    rw [hΛ, add_mulVec, dotProduct_add, ← mulVec_dotProduct_mulVec B, hBθ, dotProduct_zero,
      add_zero, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec θ Φᵀ, vecMul_transpose]
  have hobj : ∀ θ ∈ Θ, penalizedObjective (Φ.submatrix X id) y Λ β θ =
      penalizedObjective ((1 : Matrix σ σ ℝ).submatrix X id) y Δ β (Φ *ᵥ θ) := by
    intro θ hθ
    unfold penalizedObjective
    rw [hpen θ hθ, submatrix_id_mulVec, submatrix_one_mulVec]
  apply eq_penalizedEstimate_of_le hΔ hβ
  intro f
  obtain ⟨w, hw⟩ := hΦ f
  rw [toLin'_apply] at hw
  obtain ⟨θ, hθ, g, hg, hθg⟩ := Submodule.mem_sup.1 (hΘ.sup_eq_top ▸ Submodule.mem_top (x := w))
  have hΦg : Φ *ᵥ g = 0 := by rwa [LinearMap.mem_ker, toLin'_apply] at hg
  have hΦθ : Φ *ᵥ θ = f := by rw [← hw, ← hθg, mulVec_add, hΦg, add_zero]
  rw [← hobj w₀ hw₀mem, ← hΦθ, ← hobj θ hθ]
  exact penalizedObjective_penalizedEstimate_le horth.1 hβ θ

omit [Fintype ν] in
private theorem submatrix_one_mul [Fintype σ] [DecidableEq σ] {κ : Type*} (X : ν → σ)
    (K : Matrix σ κ ℝ) : ((1 : Matrix σ σ ℝ).submatrix X id) * K = K.submatrix X id := by
  calc ((1 : Matrix σ σ ℝ).submatrix X id) * K =
        (1 : Matrix σ σ ℝ).submatrix X id * K.submatrix id id := by
        rw [submatrix_id_id]
    _ = ((1 : Matrix σ σ ℝ) * K).submatrix X id :=
        (submatrix_mul _ _ _ _ _ Function.bijective_id).symm
    _ = K.submatrix X id := by rw [Matrix.one_mul]

omit [Fintype ν] in
private theorem mul_submatrix_one_transpose [Fintype σ] [DecidableEq σ] (X : ν → σ)
    (K : Matrix σ σ ℝ) : K * ((1 : Matrix σ σ ℝ).submatrix X id)ᵀ = K.submatrix id X := by
  calc K * ((1 : Matrix σ σ ℝ).submatrix X id)ᵀ =
        K.submatrix id id * (1 : Matrix σ σ ℝ).submatrix id X := by
        rw [submatrix_id_id, transpose_submatrix, transpose_one]
    _ = (K * 1).submatrix id X := (submatrix_mul _ _ _ _ _ Function.bijective_id).symm
    _ = K.submatrix id X := by rw [Matrix.mul_one]

/-- **The estimate in function space with an inverse kernel.** For a positive definite matrix
`K : Matrix σ σ ℝ`, indices `X : ν → σ`, data `y : ν → ℝ` and `β > 0`, the penalized estimate for
the rows of the identity matrix at `X`, with penalty `K⁻¹`, the minimizer of
`‖y - f ∘ X‖² + β fᵀ K⁻¹ f` over `f : σ → ℝ`, is `K_{*X} (K_{XX} + β I)⁻¹ y`, where `K_{*X}` is the
matrix of the columns of `K` at `X` and `K_{XX}` that of its rows and columns at `X`.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Definition 4 with Eq.
(3), and Lemma 3 (Sects. 2.3 and 3.2), which state it for `β = σ_n²`, the noise variance of
Gaussian-process regression: the mean of the posterior (3) is the maximum a posteriori estimate, and
Lemma 3, for the identity matrix as design, makes that estimate this minimizer. -/
theorem penalizedEstimate_submatrix_one_inv [Fintype σ] [DecidableEq σ] [DecidableEq ν]
    {K : Matrix σ σ ℝ} (hK : K.PosDef) (X : ν → σ) (y : ν → ℝ) {β : ℝ} (hβ : 0 < β) :
    penalizedEstimate ((1 : Matrix σ σ ℝ).submatrix X id) y K⁻¹ β =
      (K.submatrix id X * (K.submatrix X X + β • 1)⁻¹) *ᵥ y := by
  set S := ((1 : Matrix σ σ ℝ).submatrix X id) with hS
  set H := Sᵀ * S + β • K⁻¹ with hH
  set N := K.submatrix X X + β • (1 : Matrix ν ν ℝ) with hN
  have hKdet : IsUnit K.det := (isUnit_iff_isUnit_det K).mp hK.isUnit
  have hHpd : H.PosDef := posDef_normal hK.inv hβ
  have hHdet : IsUnit H.det := (isUnit_iff_isUnit_det H).mp hHpd.isUnit
  have hSKS : S * K * Sᵀ = K.submatrix X X := by
    rw [Matrix.mul_assoc, hS, mul_submatrix_one_transpose, submatrix_one_mul]
    rfl
  have hNpd : N.PosDef := by
    have h1 : (S * K * Sᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        hK.posSemidef.mul_mul_conjTranspose_same S
    rw [hN, ← hSKS, add_comm]
    exact (PosDef.one.smul hβ).add_posSemidef h1
  have hNdet : IsUnit N.det := (isUnit_iff_isUnit_det N).mp hNpd.isUnit
  have hKS : K * Sᵀ = K.submatrix id X := mul_submatrix_one_transpose X K
  have key : H * (K * Sᵀ) = Sᵀ * N := by
    rw [hH, hN, ← hSKS, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, ← Matrix.mul_assoc K⁻¹, nonsing_inv_mul K hKdet, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have key2 : H⁻¹ * Sᵀ = K * Sᵀ * N⁻¹ := by
    calc H⁻¹ * Sᵀ = H⁻¹ * (Sᵀ * N) * N⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv N hNdet, Matrix.mul_one]
      _ = H⁻¹ * (H * (K * Sᵀ)) * N⁻¹ := by rw [key]
      _ = K * Sᵀ * N⁻¹ := by
          rw [← Matrix.mul_assoc H⁻¹, nonsing_inv_mul H hHdet, Matrix.one_mul]
  rw [penalizedEstimate, ← hH, mulVec_mulVec, key2, hKS]

omit [Fintype ν] in
theorem penalizedObjective_one {m : ℕ} (X : Matrix (Fin m) ι ℝ) (y : Fin m → ℝ) (lam : ℝ)
    (θ : ι → ℝ) : penalizedObjective X y 1 lam θ = ridge X y lam θ := by
  rw [penalizedObjective, ridge, rss, one_mulVec]

omit [Fintype ν] in
theorem penalizedEstimate_one {m : ℕ} (X : Matrix (Fin m) ι ℝ) (y : Fin m → ℝ) (lam : ℝ) :
    penalizedEstimate X y 1 lam = ridgeEstimate X y lam :=
  rfl

end Cslib.MachineLearning.LeastSquares
