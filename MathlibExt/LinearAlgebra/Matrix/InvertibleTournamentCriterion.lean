/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# When is the inverse of a tournament skew-adjacency matrix another tournament matrix?

For determinant one, a principal minor obtained by deleting $i,j$ is the square of the inverse
entry at $(i,j)$. The inverse has odd entries off the diagonal, so all these minors are at least
one. Their sum is the quadratic coefficient of the characteristic polynomial: it attains the
number of vertex pairs exactly when every deletion has determinant one.
-/

open Matrix Finset
open MathlibExt.GraphTheory.TournamentScoreSequenceWanted (IsTournament)

namespace TournamentInverse

variable {n : ℕ}

/-- **Skew-adjacency matrix of a tournament.**

For an orientation on $n$ vertices, the $(i,j)$ entry is zero when $i=j$, one if $i$ beats $j$,
and minus one otherwise. In a tournament each distinct pair has exactly one winner, so the
opposite entry has the opposite sign.

Source: W. Belkouche, A. Boussaïri, A. Chaïchaâ and S. Lakhlifi, *On unimodular tournaments*,
Linear Algebra and its Applications 632 (2022), 50–60
([DOI](https://doi.org/10.1016/j.laa.2021.09.014)), read in
[arXiv:2109.11809v1, §1, p. 1](https://arxiv.org/pdf/2109.11809v1#page=1). The Boolean
encoding uses the existing tournament convention that a true arc points from winner to loser. -/
@[expose] public def skewAdjacency (T : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if i = j then 0 else if T i j then 1 else -1

private lemma skew_transpose (T : Fin n → Fin n → Bool) (hT : IsTournament T) :
    (skewAdjacency T)ᵀ = -skewAdjacency T := by
  ext i j
  by_cases h : i = j
  · subst j; simp [skewAdjacency]
  · have ht := hT.2 i j h
    cases a : T i j <;> cases b : T j i <;> simp_all [skewAdjacency, Ne.symm h]

private lemma skew_off (T : Fin n → Fin n → Bool) {i j : Fin n} (h : i ≠ j) :
    skewAdjacency T i j = 1 ∨ skewAdjacency T i j = -1 := by
  cases ht : T i j <;> simp [skewAdjacency, h, ht]

private lemma realizable_iff_square (M : Matrix (Fin n) (Fin n) ℤ) (hsk : Mᵀ = -M) :
    (∃ U : Fin n → Fin n → Bool, IsTournament U ∧ M = skewAdjacency U) ↔
      ∀ i j, i ≠ j → M i j ^ 2 = 1 := by
  constructor
  · rintro ⟨U, _, rfl⟩ i j hij
    rcases skew_off U hij with h | h <;> rw [h] <;> norm_num
  · intro h
    have skew (i j : Fin n) : M j i = -M i j := congrFun (congrFun hsk i) j
    have diag (i : Fin n) : M i i = 0 := by have := skew i i; omega
    have signs (i j : Fin n) (hij : i ≠ j) : M i j = 1 ∨ M i j = -1 := by
      have hf : (M i j - 1) * (M i j + 1) = 0 := by nlinarith [h i j hij]
      rcases mul_eq_zero.mp hf with hv | hv <;> omega
    let U := fun i j ↦ if M i j = 1 then true else false
    refine ⟨U, ⟨fun i ↦ by simp [U, diag i], ?_⟩, ?_⟩
    · intro i j hij
      rcases signs i j hij with v | v <;> simp [U, skew i j, v]
    · ext i j
      by_cases hij : i = j
      · subst j; simp [skewAdjacency, diag]
      · rcases signs i j hij with v | v <;> simp [U, skewAdjacency, hij, v]

/- An integral skew-symmetric matrix of determinant one has even order. -/
private theorem even_order {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (hd : S.det = 1)
    (hs : Sᵀ = -S) : Even n := by
  rcases Nat.even_or_odd n with h | h
  · exact h
  · have heq := congrArg Matrix.det hs
    simp [Matrix.det_neg, hd, h.neg_one_pow] at heq

/- The inverse of an integral skew-symmetric matrix of determinant one is skew-symmetric. -/
private theorem inv_skew {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (hd : S.det = 1)
    (hs : Sᵀ = -S) : (S⁻¹)ᵀ = -S⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hs]
  apply Matrix.inv_eq_left_inv
  rw [neg_mul_neg, Matrix.nonsing_inv_mul S (hd ▸ isUnit_one)]

/- The inverse of a skew-symmetric tournament matrix of determinant one has odd
entries off the diagonal. -/
private theorem inv_odd {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (hd : S.det = 1)
    (hs : Sᵀ = -S) (hz : ∀ i, S i i = 0)
    (ho : ∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1) :
    ∀ i j, i ≠ j → Odd (S⁻¹ i j) := by
  let red : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) (ZMod 2) :=
    (Int.castRingHom (ZMod 2)).mapMatrix
  let J : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun _ _ => 1
  have hred : red S = J + 1 := by
    ext i j
    change (S i j : ZMod 2) = 1 + (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j
    by_cases hij : i = j
    · subst j
      rw [hz, Int.cast_zero, Matrix.one_apply_eq]
      rfl
    · rw [Matrix.one_apply_ne hij, add_zero]
      rcases ho i j hij with h | h <;> rw [h] <;> rfl
  have hJJ : J * J = 0 := by
    ext i j
    simp [Matrix.mul_apply, J, (even_order S hd hs).natCast_zmod_two]
  have hsum : J + J = 0 := by
    ext i j
    change (1 : ZMod 2) + 1 = 0
    rfl
  have hsq : red S * red S = 1 := by
    rw [hred, add_mul, mul_add, hJJ, mul_one, zero_add, one_mul, ← add_assoc, hsum, zero_add]
  have hleft : red S⁻¹ * red S = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul S (hd ▸ isUnit_one), map_one]
  have hinv : red S⁻¹ = J + 1 := (Matrix.left_inv_eq_left_inv hleft hsq).trans hred
  intro i j hij
  apply ZMod.intCast_eq_one_iff_odd.mp
  have hij' := congrArg (fun A : Matrix (Fin n) (Fin n) (ZMod 2) => A i j) hinv
  simpa [red, J, Matrix.one_apply_ne hij] using hij'

/- For an integer matrix of determinant one with skew-symmetric inverse, deleting the rows
and columns at two distinct indices `i` and `j` gives a principal minor equal to the square
of the `(i, j)` entry of the inverse. -/
private theorem det_pair_compl_eq_inv_entry_sq {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ)
    (hdet : S.det = 1) (hsk : (S⁻¹)ᵀ = -(S⁻¹)) {i j : Fin n} (hij : i ≠ j) :
    (S.submatrix (Subtype.val : ({i, j}ᶜ : Finset (Fin n)) → Fin n) Subtype.val).det =
      (S⁻¹ i j) ^ 2 := by
  classical
  let p : Finset (Fin n) := {i, j}
  let Iₙ : Matrix (Fin n) (Fin n) ℤ := 1
  let A := Matrix.of (pᶜ.piecewise S.row Iₙ.row)
  let B := Matrix.of (p.piecewise (S⁻¹).row Iₙ.row)
  have hunit : IsUnit S.det := hdet ▸ isUnit_one
  -- On the retained rows the product is `S * S⁻¹`; on the deleted rows it is `1 * S⁻¹`.
  have hAB : A * S⁻¹ = B := by
    ext r c
    by_cases hr : r ∈ p
    · simpa [A, B, Iₙ, Matrix.mul_apply, Finset.piecewise, hr, Matrix.row] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M r c) (one_mul (S⁻¹))
    · simpa [A, B, Iₙ, Matrix.mul_apply, Finset.piecewise, hr, Matrix.row] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M r c) (S.mul_nonsing_inv hunit)
  let e : Fin 2 ≃ p := {
    toFun := fun k => if k = 0 then ⟨i, by simp [p]⟩ else ⟨j, by simp [p]⟩
    invFun := fun x => if x.val = i then 0 else 1
    left_inv := by intro k; fin_cases k <;> simp [hij.symm]
    right_inv := by
      rintro ⟨x, hx⟩
      have hx' : x = i ∨ x = j := by simpa [p] using hx
      rcases hx' with rfl | rfl <;> apply Subtype.ext <;> simp [hij.symm] }
  have hneg (a b : Fin n) : S⁻¹ b a = -(S⁻¹ a b) :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M a b) hsk
  have hdiag (a : Fin n) : S⁻¹ a a = 0 := by have := hneg a a; omega
  let C : Matrix p p ℤ := (S⁻¹).submatrix Subtype.val Subtype.val
  calc
    _ = A.det := (Matrix.det_piecewise_one_eq_submatrix_det S pᶜ).symm
    _ = B.det := by rw [← hAB, Matrix.det_mul, S.det_nonsing_inv, hdet, Ring.inverse_one, mul_one]
    _ = C.det := Matrix.det_piecewise_one_eq_submatrix_det (S⁻¹) p
    _ = (C.submatrix e e).det := (Matrix.det_submatrix_equiv_self e C).symm
    _ = _ := by
      rw [Matrix.det_fin_two]
      change S⁻¹ i i * S⁻¹ j j - S⁻¹ i j * S⁻¹ j i = _
      rw [hdiag i, hdiag j, hneg i j, mul_neg, zero_mul, zero_sub, neg_neg, pow_two]

/- A set of codimension two omits exactly two distinct indices. -/
private theorem exists_eq_compl_pair_of_card {n : ℕ} (hn : 2 ≤ n) (s : Finset (Fin n))
    (hs : s.card = n - 2) : ∃ i j : Fin n, i ≠ j ∧ s = ({i, j} : Finset (Fin n))ᶜ := by
  have hc : sᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hs, Nat.sub_sub_self hn]
  obtain ⟨i, j, hij, h⟩ := Finset.card_eq_two.mp hc
  exact ⟨i, j, hij, by rw [← h, compl_compl]⟩

/- If all principal minors of codimension two are at least one, they all equal one
exactly when the quadratic coefficient of the characteristic polynomial counts them. -/
private theorem minor_iff_coeff {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (hn : 2 ≤ n) (he : Even n)
    (pos : ∀ s : Finset (Fin n), s.card = n - 2 →
      1 ≤ (S.submatrix (Subtype.val : s → Fin n) Subtype.val).det) :
    (∀ s : Finset (Fin n), s.card = n - 2 →
      (S.submatrix (Subtype.val : s → Fin n) Subtype.val).det = 1) ↔
      S.charpoly.coeff 2 = (n.choose 2 : ℤ) := by
  classical
  let sets := (Finset.univ : Finset (Fin n)).powersetCard (n - 2)
  let minor (s : Finset (Fin n)) := (S.submatrix (Subtype.val : s → Fin n) Subtype.val).det
  have hev : Even (n - 2) := by
    obtain ⟨k, hk⟩ := he
    exact ⟨k - 1, by omega⟩
  have hcoeff : S.charpoly.coeff 2 = ∑ s ∈ sets, minor s := by
    simpa [sets, minor, Nat.sub_sub_self hn, hev.neg_one_pow] using
      S.charpoly_coeff_eq_sum_minors (n - 2) (by simp)
  calc
    _ ↔ ∀ s ∈ sets, 1 = minor s := by simp [sets, minor, eq_comm]
    _ ↔ (∑ _s ∈ sets, (1 : ℤ)) = ∑ s ∈ sets, minor s :=
      (Finset.sum_eq_sum_iff_of_le fun s hs ↦ pos s (Finset.mem_powersetCard.mp hs).2).symm
    _ ↔ _ := by rw [← hcoeff]; simp [sets, Nat.choose_symm hn, eq_comm]

/-- **Three criteria for an invertible unimodular tournament.**

Let $T$ be a tournament on $n\ge2$ vertices. Its integer skew-adjacency matrix $S$ has zero
diagonal, $S_{ij}=1$ if $i$ beats $j$, and $S_{ij}=-1$ if $j$ beats $i$. Suppose $\det S=1$.
Then every off-diagonal entry of $S^{-1}$ is odd, and the following are equivalent:

* $S^{-1}$ is the skew-adjacency matrix of a tournament on the same vertices.
* Every principal submatrix of $S$ of order $n-2$ has determinant one.
* The coefficient of $x^2$ in $\det(xI-S)$ equals $\binom n2$.

Source: W. Belkouche, A. Boussaïri, A. Chaïchaâ and S. Lakhlifi, *On unimodular tournaments*,
Linear Algebra and its Applications 632 (2022), 50–60
([DOI](https://doi.org/10.1016/j.laa.2021.09.014)), read in
[arXiv:2109.11809v1, §4, Proposition 4.1, pp. 5–6](https://arxiv.org/pdf/2109.11809v1#page=5).
The source gives the three equivalences and parity, with the complementary-minor identity in
Eqs. (3)–(4). The proof here obtains inverse parity by reducing the matrix modulo two. -/
public theorem invertible_tournament_criterion (hn : 2 ≤ n) (T : Fin n → Fin n → Bool)
    (hT : IsTournament T) (hd : (skewAdjacency T).det = 1) :
    let S := skewAdjacency T
    (∀ i j, i ≠ j → Odd (S⁻¹ i j)) ∧
      ((∃ U : Fin n → Fin n → Bool, IsTournament U ∧ S⁻¹ = skewAdjacency U) ↔
        ∀ s : Finset (Fin n), s.card = n - 2 →
          (S.submatrix (Subtype.val : s → Fin n) Subtype.val).det = 1) ∧
      ((∀ s : Finset (Fin n), s.card = n - 2 →
          (S.submatrix (Subtype.val : s → Fin n) Subtype.val).det = 1) ↔
        S.charpoly.coeff 2 = (n.choose 2 : ℤ)) := by
  let S := skewAdjacency T
  have hsk : Sᵀ = -S := skew_transpose T hT
  have hsi := inv_skew S hd hsk
  have ho := inv_odd S hd hsk (fun i ↦ by simp [S, skewAdjacency])
    (fun _ _ hij ↦ skew_off T hij)
  have hsquare {i j : Fin n} (hij : i ≠ j) := det_pair_compl_eq_inv_entry_sq S hd hsi hij
  refine ⟨ho, ?_, ?_⟩
  · rw [realizable_iff_square _ hsi]
    constructor
    · intro hall s hs
      obtain ⟨i, j, hij, rfl⟩ := exists_eq_compl_pair_of_card hn s hs
      exact (hsquare hij).trans (hall i j hij)
    · intro hall i j hij
      rw [← hsquare hij]
      apply hall
      simp [Finset.card_compl, hij]; omega
  · apply minor_iff_coeff S hn (even_order S hd hsk)
    intro s hs
    obtain ⟨i, j, hij, rfl⟩ := exists_eq_compl_pair_of_card hn s hs
    rw [hsquare hij]
    obtain ⟨k, hk⟩ := ho i j hij
    have h : S⁻¹ i j ≠ 0 := by omega
    have hp := sq_pos_of_ne_zero h
    omega

end TournamentInverse
