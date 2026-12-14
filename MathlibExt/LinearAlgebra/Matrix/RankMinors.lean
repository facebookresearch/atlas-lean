/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.RankManifold
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank and minors

The rank of a matrix over a field is the largest order of a nonzero minor
(`Matrix.isGreatest_rank_minors`), so it is at most $r$ exactly when every minor of order $r + 1$
vanishes (`Matrix.rank_le_iff_forall_det_submatrix_eq_zero`). The rank of a matrix whose entries
are polynomials in one variable is the same at every point except finitely many, where it is
smaller (`Matrix.exists_rank_map_eval_le_and_finite`).

A minor of order `k` is the determinant of the submatrix on `k` distinct rows and `k` distinct
columns, encoded by embeddings `Fin k ↪ m` and `Fin k ↪ n`. The existence of a nonzero minor
of order equal to the rank is `Matrix.exists_isUnit_det_submatrix_of_rank_eq`.

## References

* S. Treil, *Linear Algebra Done Wrong*, 2017, Chapter 3, Theorem 6.1 and Corollary 6.2,
  p. 96. https://www.math.brown.edu/streil/papers/LADW/LADW_2017-09-04.pdf
* [J. F. Buss, G. S. Frandsen and J. O. Shallit, *The computational complexity of some problems of
  linear algebra* (§1)][buss1997computational]
-/

@[expose] public section

namespace Matrix

variable {K : Type*} [Field K] {m n : Type*} [Fintype n]

/-- **A nonzero minor bounds the rank from below.** Let $A$ be a matrix over a field $K$ with
finitely many columns (its rows may be indexed by any set), and let $r_1, \dots, r_k$ be row
indices and $c_1, \dots, c_k$ column indices (not required to be distinct). If the $k \times k$
matrix $(A_{r_i c_j})$ has nonzero determinant, then $k \le \operatorname{rank} A$.

This is the first half of the proof of Theorem 6.1 of Chapter 3 of S. Treil, *Linear Algebra
Done Wrong* (2017), p. 96, which shows that every minor of order greater than the rank of an
$m \times n$ matrix is zero; the cases of infinitely many rows and of repeated row or column
indices are derived here. -/
theorem le_rank_of_det_submatrix_ne_zero {k : ℕ} (A : Matrix m n K) (r : Fin k → m)
    (c : Fin k → n) (h : (A.submatrix r c).det ≠ 0) : k ≤ A.rank := by
  have hk := rank_of_det_ne_zero h
  rw [Fintype.card_fin] at hk
  exact hk ▸ rank_submatrix_le A r c

/-- **The rank is the largest order of a nonzero minor.** Let $A$ be a matrix over a field $K$
with finitely many rows and columns. Call a natural number $k$ admissible if there are $k$
distinct rows $r_1, \dots, r_k$ and $k$ distinct columns $c_1, \dots, c_k$ of $A$ such that the
minor $\det (A_{r_i c_j})_{i, j = 1}^{k}$ is nonzero. Then $\operatorname{rank} A$ is admissible
and every admissible $k$ satisfies $k \le \operatorname{rank} A$: the rank of $A$ is the
greatest admissible number. The order $k = 0$ is always admissible, as the empty minor has
determinant $1$, so for the zero matrix the greatest admissible number is $0$.

S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 3, Theorem 6.1, p. 96, states this for a
nonzero matrix; the case of the zero matrix is derived here. -/
theorem isGreatest_rank_minors [Finite m] (A : Matrix m n K) :
    IsGreatest {k : ℕ | ∃ (r : Fin k ↪ m) (c : Fin k ↪ n), (A.submatrix r c).det ≠ 0}
      A.rank := by
  have := Fintype.ofFinite m
  refine ⟨?_, ?_⟩
  · obtain ⟨r, c, h⟩ := exists_isUnit_det_submatrix_of_rank_eq A rfl
    exact ⟨r, c, h.ne_zero⟩
  · rintro k ⟨r, c, h⟩
    exact le_rank_of_det_submatrix_ne_zero A r c h

/-- **Rank at most $r$ means that the minors of order $r + 1$ vanish.** Let $K$ be a field, let
$A$ be a matrix over $K$ with finitely many rows and columns, and let $r$ be a natural number.
Then $\operatorname{rank} A \le r$ if and only if every minor of $A$ of order $r + 1$ vanishes:
$\det (A_{f(i) g(j)})_{i, j = 0}^{r} = 0$ for every injective map $f$ from $\{0, \dots, r\}$ to
the rows of $A$ and every injective map $g$ from $\{0, \dots, r\}$ to its columns. If $A$ has
fewer than $r + 1$ rows or columns, there is no such minor and $\operatorname{rank} A \le r$.

Source: [J. F. Buss, G. S. Frandsen and J. O. Shallit, *The computational complexity of some
problems of linear algebra* (§1, p. 2)][buss1997computational], which notes that the rank is the
maximum size of an invertible minor; the equivalence for each $r$ is derived here. -/
theorem rank_le_iff_forall_det_submatrix_eq_zero [Finite m] (A : Matrix m n K) (r : ℕ) :
    A.rank ≤ r ↔ ∀ (f : Fin (r + 1) ↪ m) (g : Fin (r + 1) ↪ n), (A.submatrix f g).det = 0 := by
  have := Fintype.ofFinite m
  constructor
  · intro h f g
    by_contra hne
    have := le_rank_of_det_submatrix_ne_zero A f g hne
    omega
  · intro h
    refine le_of_not_gt fun hlt => ?_
    obtain ⟨ρ, γ, hdet⟩ := exists_isUnit_det_submatrix_of_rank_eq A rfl
    let e : Fin (r + 1) ↪ Fin A.rank := Fin.castLEEmb hlt
    have hC : LinearIndependent K (A.submatrix ρ γ).row :=
      linearIndependent_row_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hdet)
    have hrow : ((A.submatrix ρ γ).submatrix e id).row = (A.submatrix ρ γ).row ∘ e := by
      funext i j
      rfl
    have hrank : ((A.submatrix ρ γ).submatrix e id).rank = r + 1 := by
      rw [LinearIndependent.rank_matrix (hrow ▸ hC.comp e e.injective), Fintype.card_fin]
    obtain ⟨ρ', γ', hdet'⟩ := exists_isUnit_det_submatrix_of_rank_eq _ hrank
    exact hdet'.ne_zero (h (ρ'.trans (e.trans ρ)) (γ'.trans γ))

open Polynomial in
/-- **The rank of a polynomial matrix is generically constant.** Let $K$ be a field and let
$A(x)$ be a matrix with finitely many rows and columns whose entries are polynomials in one
variable $x$ with coefficients in $K$, and write $A(x_0)$ for the matrix over $K$ obtained by
evaluating every entry at $x_0 \in K$. Then there is a natural number $r$ such that
$\operatorname{rank} A(x_0) \le r$ for every $x_0 \in K$ and $\operatorname{rank} A(x_0) < r$
for only finitely many $x_0 \in K$. In other words, the rank of $A(x_0)$ equals $r$ at every
point outside a finite set, at whose points it is smaller.

S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 3, Corollary 6.2, p. 96. -/
theorem exists_rank_map_eval_le_and_finite [Finite m] (A : Matrix m n K[X]) :
    ∃ r : ℕ, (∀ x : K, (A.map (eval x)).rank ≤ r) ∧
      {x : K | (A.map (eval x)).rank < r}.Finite := by
  classical
  have := Fintype.ofFinite m
  set f : K → ℕ := fun x => (A.map (eval x)).rank
  have hbdd : BddAbove (Set.range f) :=
    ⟨Fintype.card n, by rintro _ ⟨x, rfl⟩; exact rank_le_card_width _⟩
  obtain ⟨x₀, hx₀⟩ : sSup (Set.range f) ∈ Set.range f :=
    Nat.sSup_mem (Set.range_nonempty f) hbdd
  refine ⟨sSup (Set.range f), fun x => le_csSup hbdd ⟨x, rfl⟩, ?_⟩
  obtain ⟨ρ, γ, hdet⟩ := exists_isUnit_det_submatrix_of_rank_eq (A.map (eval x₀)) hx₀
  have heval : ∀ x : K, ((A.map (eval x)).submatrix ρ γ).det = ((A.submatrix ρ γ).det).eval x :=
    fun x => by
      rw [submatrix_map]
      exact ((evalRingHom x).map_det (A.submatrix ρ γ)).symm
  have hP : (A.submatrix ρ γ).det ≠ 0 := by
    intro h0
    apply hdet.ne_zero
    rw [heval, h0, eval_zero]
  refine (finite_setOfPred_isRoot hP).subset fun x hx => ?_
  by_contra hroot
  have hle := le_rank_of_det_submatrix_ne_zero (A.map (eval x)) ρ γ
    (by rw [heval]; exact hroot)
  exact not_lt.mpr hle hx

end Matrix
