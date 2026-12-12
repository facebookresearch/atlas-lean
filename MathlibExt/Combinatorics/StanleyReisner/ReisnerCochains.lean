/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RationalSimplicialHomologyShared
public import MathlibExt.RingTheory.CechComplex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Simplicial cocycles of a complex with vanishing reduced Betti number

For a finite simplicial complex `L` on the vertex set `ℕ`, a rational simplicial cochain with
`k` vertices per face is a function `f` on the faces of `L` with `k` vertices, and its coboundary
is `(δ f)(H) = ∑_{v ∈ H} (-1)^{#{w ∈ H | w < v}} f(H \ {v})` on the faces `H` with `k + 1`
vertices; the matrix of `δ` is the transpose of the boundary matrix `boundaryMatrix L k`.

* `MathlibExt.Combinatorics.StanleyReisner.exists_coboundary_of_reducedBetti_eq_zero`: if the
  reduced Betti number of `L` indexed by `k` vanishes, every cocycle with `k` vertices per face
  is a coboundary (for `k = 0`: is zero), since then `ker δ` and `im δ` have the same dimension.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.StanleyReisner

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.RingTheory.CechComplex

/-- Extension by zero of a function on the faces of `L` with `k` vertices. -/
noncomputable def extendFaces (L : Finset (Finset ℕ)) (k : ℕ) (φ : facesOfCard L k → ℚ)
    (G : Finset ℕ) : ℚ :=
  if h : G ∈ facesOfCard L k then φ ⟨G, h⟩ else 0

/-- The Čech sign of `v` in `H`, cast to `ℚ`, is the sign `(-1)^{#{w ∈ H | w < v}}` of the
boundary matrices. -/
theorem sign_cast_eq (v : ℕ) (H : Finset ℕ) :
    ((sign v H : ℤ) : ℚ) = (-1) ^ (H.filter (· < v)).card := by
  simp [sign]

/-- The transposed boundary matrix acts as the simplicial coboundary. -/
theorem transpose_boundaryMatrix_mulVec {L : Finset (Finset ℕ)} (k : ℕ)
    (φ : facesOfCard L k → ℚ) (σ : facesOfCard L (k + 1)) :
    ((boundaryMatrix L k).transpose.mulVec φ) σ =
      ∑ v ∈ σ.1, (sign v σ.1 : ℚ) * extendFaces L k φ (σ.1.erase v) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, boundaryMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [ite_mul, zero_mul, extendFaces, sign_cast_eq]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨σ.1.erase v, h⟩]
    · simp
    · intro τ hτ
      rw [ite_eq_right]
      intro he
      exact hτ (Subtype.ext he.symm)
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [ite_eq_right]
    intro he
    exact h (by rw [he]; exact τ.2)

/-- The number of faces with `k` vertices is the dimension of the cochains on them. -/
theorem card_facesOfCard_eq_finrank (L : Finset (Finset ℕ)) (k : ℕ) :
    (facesOfCard L k).card = Module.finrank ℚ (facesOfCard L k → ℚ) := by
  simp

/-- The kernel of the transposed boundary matrix `∂_kᵀ` has dimension `f_k - rank ∂_k`, where
`f_k` is the number of faces with `k` vertices. -/
theorem finrank_ker_transpose (L : Finset (Finset ℕ)) (k : ℕ) :
    Module.finrank ℚ (LinearMap.ker (boundaryMatrix L k).transpose.mulVecLin) =
      (facesOfCard L k).card - (boundaryMatrix L k).rank := by
  have h := LinearMap.finrank_range_add_finrank_ker (boundaryMatrix L k).transpose.mulVecLin
  rw [← Matrix.rank, Matrix.rank_transpose, ← card_facesOfCard_eq_finrank] at h
  omega

/-- **Cocycles are coboundaries when a reduced Betti number vanishes.** Let `L` be a finite
simplicial complex on `ℕ` and `k ∈ ℕ` with `reducedBetti L k = 0`. Let `f` be a rational function
on finite subsets of `ℕ` vanishing off the faces of `L` with `k` vertices, such that for every
face `H` of `L` with `k + 1` vertices `∑_{v ∈ H} (-1)^{#{w ∈ H | w < v}} f(H \ {v}) = 0`. Then
there is a rational function `g`, vanishing off the faces of `L` with `k - 1` vertices (so
`g = 0` when `k = 0`), such that `∑_{v ∈ H} (-1)^{#{w ∈ H | w < v}} g(H \ {v}) = f(H)` for every
face `H` of `L` with `k` vertices. -/
theorem exists_coboundary_of_reducedBetti_eq_zero {L : Finset (Finset ℕ)}
    (hL : IsSimplicialComplex L) {k : ℕ} (hβ : reducedBetti L k = 0) (f : Finset ℕ → ℚ)
    (hf : ∀ G, f G ≠ 0 → G ∈ L ∧ G.card = k)
    (hcoc : ∀ H ∈ L, H.card = k + 1 → ∑ v ∈ H, (sign v H : ℚ) * f (H.erase v) = 0) :
    ∃ g : Finset ℕ → ℚ, (∀ G, g G ≠ 0 → G ∈ L ∧ G.card + 1 = k) ∧
      ∀ H ∈ L, H.card = k → ∑ v ∈ H, (sign v H : ℚ) * g (H.erase v) = f H := by
  classical
  let fv : facesOfCard L k → ℚ := fun τ => f τ.1
  have hext : ∀ G, extendFaces L k fv G = f G := by
    intro G
    unfold extendFaces
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_filter.mpr (hf G (Ne.symm hne)))
  have hker : fv ∈ LinearMap.ker (boundaryMatrix L k).transpose.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext σ
    rw [transpose_boundaryMatrix_mulVec, Pi.zero_apply]
    simp only [hext]
    have hσ := Finset.mem_filter.mp σ.2
    exact hcoc σ.1 hσ.1 hσ.2
  rcases k with _ | j
  · -- `k = 0`: the coboundary map is injective, so `f = 0`
    have hβ' : ((facesOfCard L 0).card : ℤ) - (boundaryMatrix L 0).rank = 0 := by
      simpa [reducedBetti] using hβ
    have hfin : Module.finrank ℚ (LinearMap.ker (boundaryMatrix L 0).transpose.mulVecLin) = 0 := by
      rw [finrank_ker_transpose]
      omega
    have hfv : fv = 0 := by
      have := Submodule.finrank_eq_zero.mp hfin
      rw [this] at hker
      exact hker
    refine ⟨0, by simp, fun H hH hcard => ?_⟩
    have hH0 : H = ∅ := Finset.card_eq_zero.mp hcard
    subst hH0
    have : f ∅ = fv ⟨∅, Finset.mem_filter.mpr ⟨hH, rfl⟩⟩ := rfl
    rw [this, hfv]
    simp
  · -- `k = j + 1`: kernel and image of the coboundary maps have equal dimensions
    have hβ' : ((facesOfCard L (j + 1)).card : ℤ) - (boundaryMatrix L j).rank -
        (boundaryMatrix L (j + 1)).rank = 0 := by
      simpa [reducedBetti] using hβ
    have hle : LinearMap.range (boundaryMatrix L j).transpose.mulVecLin ≤
        LinearMap.ker (boundaryMatrix L (j + 1)).transpose.mulVecLin := by
      rintro _ ⟨gv, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        boundaryMatrix_mul_boundaryMatrix_eq_zero hL.isIntervalClosedFamily,
        Matrix.transpose_zero, Matrix.zero_mulVec]
    have heq : LinearMap.range (boundaryMatrix L j).transpose.mulVecLin =
        LinearMap.ker (boundaryMatrix L (j + 1)).transpose.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      rw [finrank_ker_transpose, ← Matrix.rank, Matrix.rank_transpose]
      omega
    rw [← heq] at hker
    obtain ⟨gv, hgv⟩ := hker
    rw [Matrix.mulVecLin_apply] at hgv
    refine ⟨extendFaces L j gv, fun G hG => ?_, fun H hH hcard => ?_⟩
    · unfold extendFaces at hG
      split_ifs at hG with h
      · have := Finset.mem_filter.mp h
        exact ⟨this.1, by rw [this.2]⟩
      · exact absurd rfl hG
    · have hmem : H ∈ facesOfCard L (j + 1) := Finset.mem_filter.mpr ⟨hH, hcard⟩
      have := congrFun hgv ⟨H, hmem⟩
      rw [transpose_boundaryMatrix_mulVec] at this
      exact this

end MathlibExt.Combinatorics.StanleyReisner
