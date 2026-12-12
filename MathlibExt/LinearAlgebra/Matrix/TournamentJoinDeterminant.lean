/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
public import MathlibExt.Combinatorics.Digraph.Spectral
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma

/-!
# Determinant of a tournament join

Adding the all-ones matrix to the skew adjacency matrix of a directed join makes its
lower-left block zero. The resulting determinant is multiplicative. For an even-order
skew matrix the rank-one determinant lemma shows that the all-ones update leaves the
determinant unchanged. For odd order the updated determinant is obtained by adjoining a sink.
-/

open Matrix MathlibExt.GraphTheory.TournamentScoreSequenceWanted

namespace TournamentJoin

private abbrev Orientation (n : ℕ) := Fin n → Fin n → Bool

/-- **Directed join of two tournament orientations.**

For tournaments $T$ and $U$ on $p$ and $q$ vertices, keep the arcs in each factor and direct
every cross arc from $T$ to $U$. In the resulting order the $p$ vertices of $T$ precede the
$q$ vertices of $U$. The same Boolean rule is defined on arbitrary orientations.

Source: W. Belkouche, A. Boussaïri, A. Chaïchaâ and S. Lakhlifi, *On unimodular tournaments*,
Linear Algebra and its Applications 632 (2022), 50–60,
[DOI](https://doi.org/10.1016/j.laa.2021.09.014), read in
[arXiv:2109.11809v1, p. 2](https://arxiv.org/pdf/2109.11809v1#page=2).
The authors define the join for tournaments. -/
@[expose] public def join {p q : ℕ} (T : Fin p → Fin p → Bool) (U : Fin q → Fin q → Bool) :
    Fin (p + q) → Fin (p + q) → Bool :=
  fun i j ↦ match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | .inl a, .inl b => T a b
    | .inr a, .inr b => U a b
    | .inl _, .inr _ => true
    | .inr _, .inl _ => false

/-- **Extension of a tournament by a sink.**

For a tournament $T$ on $p$ vertices, $T^+$ keeps $T$ and adds a last vertex beaten by all
$p$ original vertices. The construction is defined on any Boolean orientation.

Source: W. Belkouche, A. Boussaïri, A. Chaïchaâ and S. Lakhlifi, *On unimodular tournaments*,
Linear Algebra and its Applications 632 (2022), 50–60,
[DOI](https://doi.org/10.1016/j.laa.2021.09.014), read in
[arXiv:2109.11809v1, p. 2](https://arxiv.org/pdf/2109.11809v1#page=2).
The authors denote the join with a singleton by $T^+$. -/
@[expose] public def sinkExtension {p : ℕ} (T : Fin p → Fin p → Bool) :
    Fin (p + 1) → Fin (p + 1) → Bool := join T (fun (_ _ : Fin 1) ↦ false)

/-- **Integer skew-adjacency matrix of a tournament.**

Given a Boolean orientation on $p$ vertices, set $S=A-A^{\mathsf T}$ for its zero–one
adjacency matrix $A$, using rows for sources. For a tournament this gives $S_{ij}=1$ on the
arc $i\to j$, $S_{ij}=-1$ on its reverse, and $S_{ii}=0$.

Source: W. Belkouche, A. Boussaïri, A. Chaïchaâ and S. Lakhlifi, *On unimodular tournaments*,
Linear Algebra and its Applications 632 (2022), 50–60,
[DOI](https://doi.org/10.1016/j.laa.2021.09.014), read in
[arXiv:2109.11809v1, p. 1](https://arxiv.org/pdf/2109.11809v1#page=1).
The authors specify the entries for tournaments. -/
@[expose] public noncomputable def skew {p : ℕ} (T : Fin p → Fin p → Bool) :
    Matrix (Fin p) (Fin p) ℤ :=
  let A := (Digraph.mk' T).adjMatrix ℤ
  A - Aᵀ

section

private theorem valid_join {p q : ℕ} (T : Orientation p) (U : Orientation q)
    (hT : IsTournament T) (hU : IsTournament U) : IsTournament (join T U) := by
  constructor
  · intro i
    cases hi : finSumFinEquiv.symm i with
    | inl a => simpa only [join, hi] using hT.1 a
    | inr a => simpa only [join, hi] using hU.1 a
  · intro i j hij
    have hn : finSumFinEquiv.symm i ≠ finSumFinEquiv.symm j := fun he ↦
      hij (finSumFinEquiv.symm.injective he)
    unfold join
    cases hi : finSumFinEquiv.symm i with
    | inl a =>
      cases hj : finSumFinEquiv.symm j with
      | inl b => exact hT.2 a b fun hab ↦ hn (hi.trans ((congrArg Sum.inl hab).trans hj.symm))
      | inr b => exact Ne.symm Bool.false_ne_true
    | inr a =>
      cases hj : finSumFinEquiv.symm j with
      | inl b => exact Bool.false_ne_true
      | inr b => exact hU.2 a b fun hab ↦ hn (hi.trans ((congrArg Sum.inr hab).trans hj.symm))

end

section

open Matrix

variable {p : ℕ}

/- Adding the all-ones matrix to a skew-symmetric integer matrix of even order
preserves its determinant. -/
private theorem det_add_ones_of_even (A : Matrix (Fin p) (Fin p) ℤ) (hA : Aᵀ = -A) (h : Even p) :
    (A + Matrix.of (fun _ _ ↦ (1 : ℤ))).det = A.det := by
  let J : Matrix (Fin p) (Fin p) ℤ := Matrix.of (fun _ _ ↦ 1)
  let u : Fin p → ℤ := fun _ ↦ 1
  have hJ : vecMulVec u u = J := by ext i j; simp [J, u, vecMulVec_apply]
  have ht : (A - J)ᵀ = -(A + J) := by
    rw [transpose_sub, hA, show Jᵀ = J from rfl, sub_eq_add_neg, neg_add]
  have heq : (A - J).det = (A + J).det := by
    rw [← det_transpose (A - J), ht, det_neg, Fintype.card_fin, h.neg_one_pow, one_mul]
  -- The two rank-one corrections are negatives of one another.
  rw [sub_eq_add_neg, ← hJ, ← vecMulVec_neg, det_add_vecMulVec, neg_dotProduct,
    det_add_vecMulVec] at heq
  change (A + J).det = A.det
  rw [← hJ, det_add_vecMulVec]
  omega

/- A skew-symmetric integer matrix of odd order has determinant zero. -/
private theorem det_skew_odd (A : Matrix (Fin p) (Fin p) ℤ) (hA : Aᵀ = -A) (h : Odd p) :
    A.det = 0 := by
  have heq := det_transpose A
  rw [hA, det_neg, Fintype.card_fin, h.neg_one_pow, neg_one_mul] at heq
  omega

end

section

open Matrix

variable {p q : ℕ}

local notation "J" => Matrix.of fun _ _ ↦ (1 : ℤ)

/- The determinant of the skew adjacency matrix plus the all-ones matrix. -/
private noncomputable def shiftDet (T : Orientation p) : ℤ := (skew T + J).det

/- Transposition negates the skew adjacency matrix. -/
private theorem skew_transpose (T : Orientation p) : (skew T)ᵀ = -(skew T) := by
  simp [skew, transpose_sub, neg_sub]

/- The shifted skew determinant is multiplicative under the directed join. -/
private theorem shiftDet_join (T : Orientation p) (U : Orientation q) :
    shiftDet (join T U) = shiftDet T * shiftDet U := by
  have hblocks : (skew (join T U) + J).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (skew T + J) (Matrix.of fun _ _ ↦ (2 : ℤ)) 0 (skew U + J) := by
    have entry {n : ℕ} (V : Orientation n) (a b : Fin n) :
        skew V a b = (if V a b then (1 : ℤ) else 0) - (if V b a then 1 else 0) := rfl
    ext i j
    cases i <;> cases j <;> simp [entry, join]
  unfold shiftDet
  rw [← det_submatrix_equiv_self finSumFinEquiv (skew (join T U) + J), hblocks,
    det_fromBlocks_zero₂₁]

/- The orientation on one vertex with no arcs has shifted skew determinant one. -/
private theorem shiftDet_singleton : shiftDet (fun (_ _ : Fin 1) ↦ false) = 1 := by
  simp [shiftDet, skew]

end

/-- **Skew-adjacency determinant of the join of two tournaments.**

Let $T,U$ be tournaments of orders $p,q$, and let $T\to U$ direct every cross arc from $T$
to $U$. Write $d(T)=\det S(T)$ for the integer skew-adjacency determinant, with $S_{ij}=1$
when $i$ beats $j$, $S_{ij}=-1$ in the reverse direction, and $S_{ii}=0$. Let $T^+$ add one
sink to $T$. The join is a tournament. For even $p,q$ its determinant is $d(T)d(U)$; for odd
$p,q$ it is $d(T^+)d(U^+)$. With different parities it is zero. The empty determinant is one.

Source: W. Belkouche, A. Boussaïri, A. Chaïchaâ and S. Lakhlifi, *On unimodular tournaments*,
Linear Algebra and its Applications 632 (2022), 50–60,
[DOI](https://doi.org/10.1016/j.laa.2021.09.014), read in
[arXiv:2109.11809v1, Theorem 2.1, p. 3](https://arxiv.org/pdf/2109.11809v1#page=3).
Theorem 2.1 states the even–even and odd–odd identities. The mixed-parity case and the case of
an empty factor are proved here. -/
public theorem determinant_join {p q : ℕ} (T : Fin p → Fin p → Bool) (U : Fin q → Fin q → Bool)
    (hT : IsTournament T) (hU : IsTournament U) :
    IsTournament (join T U) ∧
      (Even p → Even q → (skew (join T U)).det = (skew T).det * (skew U).det) ∧
      (Odd p → Odd q → (skew (join T U)).det =
        (skew (sinkExtension T)).det * (skew (sinkExtension U)).det) ∧
      (Odd (p + q) → (skew (join T U)).det = 0) := by
  have even_aux {n : ℕ} (V : Orientation n) (h : Even n) : shiftDet V = (skew V).det :=
    det_add_ones_of_even (skew V) (skew_transpose V) h
  have sink_aux {n : ℕ} (V : Orientation n) (h : Odd n) :
      (skew (sinkExtension V)).det = shiftDet V := by
    rw [← even_aux (sinkExtension V) (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr h))]
    change shiftDet (join V (fun (_ _ : Fin 1) ↦ false)) = shiftDet V
    rw [shiftDet_join, shiftDet_singleton, mul_one]
  refine ⟨valid_join T U hT hU, ?_, ?_, ?_⟩
  · intro hp hq
    rw [← even_aux (join T U) (hp.add hq), shiftDet_join, even_aux T hp, even_aux U hq]
  · intro hp hq
    rw [← even_aux (join T U) (Odd.add_odd hp hq), shiftDet_join, sink_aux T hp, sink_aux U hq]
  · intro h
    exact det_skew_odd _ (skew_transpose _) h

end TournamentJoin
