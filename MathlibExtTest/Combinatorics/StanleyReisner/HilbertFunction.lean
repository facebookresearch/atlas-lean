/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyReisner.HilbertFunction

/-!
# Tests for the Hilbert function of face rings

Face rings of a vertex, an edge and the boundary of a triangle: Hilbert function values,
membership in the Stanley–Reisner ideal, and the $h$-vector bound.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.StanleyReisner.HilbertFunction

open MathlibExt.Combinatorics.StanleyReisner
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MvPolynomial Module

/-- A single vertex. -/
abbrev vertexComplex : Finset (Finset ℕ) := {∅, {0}}

/-- An edge. -/
abbrev edgeComplex : Finset (Finset ℕ) := {∅, {0}, {1}, {0, 1}}

/-- The boundary of a triangle, a simplicial circle. -/
abbrev triangleBoundary : Finset (Finset ℕ) := {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}

theorem isSimplicialComplex_vertexComplex : IsSimplicialComplex vertexComplex := by
  unfold IsSimplicialComplex
  decide

theorem isSimplicialComplex_edgeComplex : IsSimplicialComplex edgeComplex := by
  unfold IsSimplicialComplex
  decide

theorem isSimplicialComplex_triangleBoundary : IsSimplicialComplex triangleBoundary := by
  unfold IsSimplicialComplex
  decide

/-! ### Hilbert functions of face rings -/

-- The face ring of the void complex is zero.
example : finrank ℚ (gradedPiece (stanleyReisnerIdeal ℚ ∅) 0) = 0 := by
  rw [finrank_gradedPiece_stanleyReisnerIdeal_zero (by simp [IsSimplicialComplex])]
  rfl

-- Every face ring of a nonvoid complex has a one-dimensional degree-zero piece.
example : finrank ℚ (gradedPiece (stanleyReisnerIdeal ℚ triangleBoundary) 0) = 1 := by
  rw [finrank_gradedPiece_stanleyReisnerIdeal_zero isSimplicialComplex_triangleBoundary]
  decide

-- The face ring of a vertex is `k[x]`: one monomial in each degree.
example (m : ℕ) :
    finrank ℚ (gradedPiece (stanleyReisnerIdeal ℚ vertexComplex) (m + 1)) = 1 := by
  rw [finrank_gradedPiece_stanleyReisnerIdeal_of_pos isSimplicialComplex_vertexComplex
      (by omega),
    show vertexComplex.filter Finset.Nonempty = {{0}} by decide, Finset.sum_singleton]
  simp

-- The face ring of an edge is `k[x, y]`: `m + 1` monomials in degree `m`.
example (m : ℕ) :
    finrank ℚ (gradedPiece (stanleyReisnerIdeal ℚ edgeComplex) (m + 1)) = m + 2 := by
  rw [finrank_gradedPiece_stanleyReisnerIdeal_of_pos isSimplicialComplex_edgeComplex
      (by omega),
    show edgeComplex.filter Finset.Nonempty = {{0}, {1}, {0, 1}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp
  ring

-- The face ring of the boundary of a triangle has `3m` monomials in each degree `m ≥ 1`.
example (m : ℕ) :
    finrank ℚ (gradedPiece (stanleyReisnerIdeal ℚ triangleBoundary) (m + 1)) = 3 * (m + 1) := by
  rw [finrank_gradedPiece_stanleyReisnerIdeal_of_pos isSimplicialComplex_triangleBoundary
      (by omega),
    show triangleBoundary.filter Finset.Nonempty = {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} by
      decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp
  ring

/-! ### The Stanley–Reisner ideal -/

-- `x₀ x₁ x₂` lies in the Stanley–Reisner ideal of the boundary of a triangle.
example : faceMonomial ℚ triangleBoundary Finset.univ ∈
    stanleyReisnerIdeal ℚ triangleBoundary := by
  rw [faceMonomial_mem_stanleyReisnerIdeal_iff isSimplicialComplex_triangleBoundary]
  decide

-- `x₀ x₁` does not, since `{0, 1}` is a face.
example : faceMonomial ℚ triangleBoundary {⟨0, by decide⟩, ⟨1, by decide⟩} ∉
    stanleyReisnerIdeal ℚ triangleBoundary := by
  rw [faceMonomial_mem_stanleyReisnerIdeal_iff isSimplicialComplex_triangleBoundary, not_not]
  decide

-- Neither does `x₀² x₁`, whose support `{0, 1}` is a face.
example : (monomial (Finsupp.single ⟨0, by decide⟩ 2 + Finsupp.single ⟨1, by decide⟩ 1) 1 :
    MvPolynomial (vertexSet triangleBoundary) ℚ) ∉ stanleyReisnerIdeal ℚ triangleBoundary := by
  classical
  rw [mem_stanleyReisnerIdeal_iff isSimplicialComplex_triangleBoundary, support_monomial,
    ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, not_not]
  rw [Finsupp.support_add_eq (by simp), Finsupp.support_single _ (by norm_num),
    Finsupp.support_single _ (by norm_num)]
  decide

/-! ### The main theorem -/

-- The boundary of a triangle has `h = (1, 1, 1)` with respect to `d = 2`.
example :
    (List.range 3).map (MathlibExt.Combinatorics.EulerianComplex.hVector triangleBoundary 2) =
      [1, 1, 1] := by
  decide

-- With a regular sequence of two linear forms, `k[Δ] ⧸ (θ₁, θ₂)` is one-dimensional in degree
-- `1`, and the bound `h₁ ≤ C(n - d, 1)` reads `1 ≤ 1`.
example {ℓ : List (MvPolynomial (vertexSet triangleBoundary) ℚ)}
    (hℓ : IsLinearRegularSequence ℚ triangleBoundary ℓ) (hlen : ℓ.length = 2) :
    finrank ℚ (faceRingQuotientGradedPiece ℚ triangleBoundary ℓ 1) = 1 := by
  have h := finrank_faceRingQuotientGradedPiece_eq_hVector
    isSimplicialComplex_triangleBoundary (by decide) hℓ hlen 1
  rw [show MathlibExt.Combinatorics.EulerianComplex.hVector triangleBoundary 2 1 = 1 by decide]
    at h
  exact_mod_cast h

example {ℓ : List (MvPolynomial (vertexSet triangleBoundary) ℚ)}
    (hℓ : IsLinearRegularSequence ℚ triangleBoundary ℓ) (hlen : ℓ.length = 2) (j : ℕ) :
    MathlibExt.Combinatorics.EulerianComplex.hVector triangleBoundary 2 j ≤
      (((vertexSet triangleBoundary).card - 2 + j - 1).choose j : ℤ) :=
  hVector_le_choose_of_isLinearRegularSequence isSimplicialComplex_triangleBoundary
    (by decide) hℓ hlen j

-- The bound in degree `j` for the boundary of a triangle is `C(j, j) = 1`.
example {ℓ : List (MvPolynomial (vertexSet triangleBoundary) ℚ)}
    (hℓ : IsLinearRegularSequence ℚ triangleBoundary ℓ) (hlen : ℓ.length = 2) (j : ℕ) :
    finrank ℚ (faceRingQuotientGradedPiece ℚ triangleBoundary ℓ j) ≤ 1 := by
  have h := finrank_faceRingQuotientGradedPiece_le hℓ hlen j
  rwa [show (vertexSet triangleBoundary).card = 3 by decide, show 3 - 2 + j - 1 = j by omega,
    Nat.choose_self] at h

end MathlibExtTest.Combinatorics.StanleyReisner.HilbertFunction
