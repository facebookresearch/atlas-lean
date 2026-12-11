/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Shapley–Snow formulas for fully supported square games and certified subgames -/

public section

open Convexity Matrix Finset
open MathlibExt.GameTheory.ZeroSumLP MathlibExt.GameTheory.ZeroSumOptimal

namespace MathlibExt.GameTheory.ShapleySnow

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {p q : StdSimplex ℝ (Fin n)}

-- At optimal strategies the two expected slacks are nonnegative and sum to zero.
private theorem equalize (hn : 0 < n) (hp : IsMaximinStrategy A p) (hq : IsMinimaxStrategy A q) :
    ((∀ j, 0 < q.weights j) → p.weights ᵥ* A = matrixGameValue A • 1) ∧
    ((∀ i, 0 < p.weights i) → A *ᵥ q.weights = matrixGameValue A • 1) := by
  let v := matrixGameValue A
  have hl := (isMaximinStrategy_iff hn hn A p).mp hp
  have hu := (isMinimaxStrategy_iff hn hn A q).mp hq
  let r i := p.weights i * (v - (A *ᵥ q.weights) i)
  let c j := ((p.weights ᵥ* A) j - v) * q.weights j
  have hr i : 0 ≤ r i := mul_nonneg (p.weights_nonneg i) (sub_nonneg.mpr (hu i))
  have hc j : 0 ≤ c j := mul_nonneg (sub_nonneg.mpr (hl j)) (q.weights_nonneg j)
  have cancel : (∑ i, r i) + ∑ j, c j = 0 := by
    simp only [r, c, mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, ← mul_sum,
      p.total_of_fintype, q.total_of_fintype, one_mul, mul_one]
    have h := dotProduct_mulVec (p.weights : Fin n → ℝ) A q.weights
    unfold dotProduct at h
    linarith
  have hrows : ∑ i, r i = 0 := by
    have hr' : 0 ≤ ∑ i, r i := sum_nonneg fun i _ => hr i
    have hc' : 0 ≤ ∑ j, c j := sum_nonneg fun j _ => hc j
    linarith
  have hcols : ∑ j, c j = 0 := by linarith
  constructor
  · intro pos
    funext j
    have hj := (sum_eq_zero_iff_of_nonneg (fun k _ => hc k)).1 hcols j (mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right (pos j).ne')).trans (mul_one v).symm
  · intro pos
    funext i
    have hi := (sum_eq_zero_iff_of_nonneg (fun k _ => hr k)).1 hrows i (mem_univ _)
    have := (mul_eq_zero.mp hi).resolve_left (pos i).ne'
    exact (sub_eq_zero.mp this).symm.trans (mul_one v).symm

private theorem solve_row (hd : A.det ≠ 0) {v : ℝ} (h : p.weights ᵥ* A = v • 1) :
    (p.weights : Fin n → ℝ) = v • (1 ᵥ* A⁻¹) := by
  have eq := congrArg (· ᵥ* A⁻¹) h
  simpa only [vecMul_vecMul, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd), vecMul_one,
    smul_vecMul] using eq

private theorem solve_col (hd : A.det ≠ 0) {v : ℝ} (h : A *ᵥ q.weights = v • 1) :
    (q.weights : Fin n → ℝ) = v • (A⁻¹ *ᵥ 1) := by
  have eq := congrArg (A⁻¹ *ᵥ ·) h
  simpa only [mulVec_mulVec, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd), one_mulVec,
    mulVec_smul] using eq

/-- **Shapley–Snow formulas and uniqueness for a fully supported square saddle.**
Let $A$ be an invertible real $n\times n$ matrix with $n>0$. The row player maximizes and the
column player minimizes the expected row payoff $p^TAq$. Suppose $p$ is maximin and $q$ is
minimax, both probability vectors (nonnegative entries of total mass one), and each assigns
strictly positive mass to every action. Let $v$ denote the game's maximin value, $D$ the sum
of the entries of $A^{-1}$, and $C$ the sum of all cofactors of $A$, equivalently the sum of
the entries of its adjugate. Both $D$ and $C$ are nonzero, and $v=1/D=\det(A)/C$.
With $\mathbf 1$ the all-ones vector, $p^T=v\mathbf 1^TA^{-1}$ and $q=v A^{-1}\mathbf 1$.
There are no other optimal strategies for either player, even with smaller support.

Source: Avrachenkov, Ejov, Filar and Moghaddam, *Dynamic Games and Applications* 9 (2019),
1026–1041; open version [arXiv:1712.05498v1](https://arxiv.org/pdf/1712.05498v1),
15 December 2017, Proposition 2.1, (K1)–(K2), p. 2. This is the case of the entire square game
with a fully supported optimal pair; uniqueness is a consequence under these hypotheses. -/
theorem formulas_of_full_support (hn : 0 < n) (hd : A.det ≠ 0) (hp : IsMaximinStrategy A p)
    (hq : IsMinimaxStrategy A q) (pp : ∀ i, 0 < p.weights i) (pq : ∀ j, 0 < q.weights j) :
    let v := matrixGameValue A
    let D := ∑ i, ∑ j, A⁻¹ i j
    let C := ∑ i, ∑ j, A.adjugate i j
    D ≠ 0 ∧ C ≠ 0 ∧ v = D⁻¹ ∧ v = A.det / C ∧
      (p.weights : Fin n → ℝ) = v • (1 ᵥ* A⁻¹) ∧ (q.weights : Fin n → ℝ) = v • (A⁻¹ *ᵥ 1) ∧
      (∀ p', IsMaximinStrategy A p' → p' = p) ∧ ∀ q', IsMinimaxStrategy A q' → q' = q := by
  dsimp only
  have ep := solve_row hd ((equalize hn hp hq).1 pq)
  have eq := solve_col hd ((equalize hn hp hq).2 pp)
  let D := ∑ i, ∑ j, A⁻¹ i j
  let C := ∑ i, ∑ j, A.adjugate i j
  have norm : matrixGameValue A * D = 1 := by
    calc
      _ = ∑ i, (matrixGameValue A • (A⁻¹ *ᵥ 1)) i := by simp [D, mulVec, dotProduct, mul_sum]
      _ = 1 := by rw [← eq]; exact q.total_of_fintype
  have hD : D ≠ 0 := fun h => by simp [h] at norm
  have vD := (inv_eq_of_mul_eq_one_left norm).symm
  have dC : D = A.det⁻¹ * C := by
    simp [D, C, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, mul_sum]
  have hC : C ≠ 0 := fun h => hD (by simp [dC, h])
  refine ⟨hD, hC, vD, ?_, ep, eq, ?_, ?_⟩
  · rw [vD, dC, _root_.mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm]
  · intro p' hp'
    have e := (solve_row hd ((equalize hn hp' hq).1 pq)).trans ep.symm
    exact StdSimplex.ext (Finsupp.ext fun i => congrFun e i)
  · intro q' hq'
    have e := (solve_col hd ((equalize hn hp hq').2 pp)).trans eq.symm
    exact StdSimplex.ext (Finsupp.ext fun i => congrFun e i)

/-- **A positive inverse-sum certificate for a fully supported saddle.**
Let the row payoff matrix $A$ be real and square of order $n>0$, with nonzero determinant.
Write $D$ for the sum of every entry of $A^{-1}$. Suppose each column sum of $A^{-1}$ divided
by $D$ is positive and likewise each row sum divided by $D$ is positive. Division by zero is
interpreted as zero, so these conditions exclude $D=0$. Then the maximin value is $1/D$.
There are probability vectors $p,q$ (nonnegative entries summing to one) given respectively by
the normalized column and row sums. The row player maximizes $p^TAq$ and $p$ is maximin;
the column player minimizes it and $q$ is minimax. Both play every action with positive mass.

Source: Avrachenkov, Ejov, Filar and Moghaddam, *Dynamic Games and Applications* 9 (2019),
1026–1041; open version [arXiv:1712.05498v1](https://arxiv.org/pdf/1712.05498v1),
15 December 2017, Proposition 2.1, (K1)–(K2), p. 2. This sufficient test is a converse for a
specified invertible square matrix, not an existence result for kernels of rectangular games. -/
theorem optimal_of_positive_inverse_sums (hn : 0 < n) (hd : A.det ≠ 0)
    (hr : ∀ j, 0 < ((∑ i, ∑ k, A⁻¹ i k)⁻¹ • (1 ᵥ* A⁻¹)) j)
    (hc : ∀ i, 0 < ((∑ k, ∑ j, A⁻¹ k j)⁻¹ • (A⁻¹ *ᵥ 1)) i) :
    let v := (∑ i, ∑ j, A⁻¹ i j)⁻¹
    matrixGameValue A = v ∧ ∃ p q : StdSimplex ℝ (Fin n),
      (p.weights : Fin n → ℝ) = v • (1 ᵥ* A⁻¹) ∧ (q.weights : Fin n → ℝ) = v • (A⁻¹ *ᵥ 1) ∧
      IsMaximinStrategy A p ∧ IsMinimaxStrategy A q := by
  let D := ∑ i, ∑ j, A⁻¹ i j
  have hD : D ≠ 0 := by
    intro he
    have h := hr ⟨0, hn⟩
    change 0 < (D⁻¹ • (1 ᵥ* A⁻¹)) _ at h
    simp [he] at h
  let mk (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hs : ∑ i, a i = 1) : StdSimplex ℝ (Fin n) :=
    ⟨Finsupp.equivFunOnFinite.symm a, fun i => (ha i).le, by simpa [Finsupp.sum_fintype] using hs⟩
  let p := mk _ hr (by
    change ∑ j, D⁻¹ * (1 ᵥ* A⁻¹) j = 1
    rw [← mul_sum]
    simpa [D, vecMul, dotProduct, sum_comm] using inv_mul_cancel₀ hD)
  let q := mk _ hc (by
    change ∑ i, D⁻¹ * (A⁻¹ *ᵥ 1) i = 1
    simpa [D, mulVec, dotProduct, ← mul_sum] using inv_mul_cancel₀ hD)
  have ep : (p.weights : Fin n → ℝ) = D⁻¹ • (1 ᵥ* A⁻¹) := rfl
  have eq : (q.weights : Fin n → ℝ) = D⁻¹ • (A⁻¹ *ᵥ 1) := rfl
  have hpa : p.weights ᵥ* A = D⁻¹ • 1 := by
    rw [ep, smul_vecMul, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), vecMul_one]
  have haq : A *ᵥ q.weights = D⁻¹ • 1 := by
    rw [eq, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]
  have cert := matrixGameValue_eq_of_certificate (A := A) p q (t := D⁻¹)
    (fun j => by rw [hpa]; simp) (fun i => by rw [haq]; simp)
  exact ⟨cert.1, p, q, ep, eq, cert.2⟩

private theorem sum_map_weights {a b : ℕ} (I : Fin a ↪ Fin b) (p : StdSimplex ℝ (Fin a))
    (g : Fin b → ℝ) : (∑ j, (p.map I).weights j * g j) = ∑ i, p.weights i * g (I i) := by
  rw [StdSimplex.weights_map, ← Finsupp.sum_fintype _ (fun j t => t * g j) (by simp),
    Finsupp.sum_mapDomain_index (by simp) (by intros; apply add_mul)]
  exact Finsupp.sum_fintype _ _ (by simp)

/-- **Verification of a square kernel in a rectangular payoff matrix.**
Let $A$ be a real $m\times k$ matrix. Fix $n>0$ and injections $I,J$ selecting $n$ distinct
rows and $n$ distinct columns, so both action sets are nonempty. Assume the selected square
matrix $B$ is invertible. Write $D$ for the sum of its inverse entries, $v=1/D$, and let
$r,c$ be respectively the column sums and row sums of $B^{-1}$ divided by $D$. Each entry of
$r$ and $c$ must be strictly positive (division by zero gives zero). For each unselected
column $j$ require $\sum_a r_a A_{I(a),j}\ge v$; for each unselected row $i$ require
$\sum_b A_{i,J(b)}c_b\le v$.

In both games row maximizes and column minimizes the expected row payoff over probability
vectors. Both games have value $v$, also $\det(B)$ divided by the sum of the cofactors of $B$.
The vectors $r,c$ are distributions on the selected actions. Assigning zero mass elsewhere
gives a maximin row strategy and a minimax column strategy of the full game.

Source: Avrachenkov, Ejov, Filar and Moghaddam, *Dynamic Games and Applications* 9 (2019),
1026–1041; open version [arXiv:1712.05498v1](https://arxiv.org/pdf/1712.05498v1),
15 December 2017, Proposition 2.1, (K1)–(K2), p. 2. This verifies a given block with positive
normalized sums; it does not assert that every rectangular game admits such a block. -/
theorem value_of_certified_block {m k : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin k) ℝ)
    (I : Fin n ↪ Fin m) (J : Fin n ↪ Fin k) :
    let B := A.submatrix I J
    let v := (∑ i, ∑ j, B⁻¹ i j)⁻¹
    let r := v • (1 ᵥ* B⁻¹)
    let c := v • (B⁻¹ *ᵥ 1)
    B.det ≠ 0 → (∀ j, 0 < r j) → (∀ i, 0 < c i) →
      (∀ j ∉ Set.range J, v ≤ ∑ a, r a * A (I a) j) →
      (∀ i ∉ Set.range I, (∑ b, A i (J b) * c b) ≤ v) →
      matrixGameValue A = v ∧ matrixGameValue B = v ∧ v = B.det / (∑ i, ∑ j, B.adjugate i j) ∧
      ∃ p q : StdSimplex ℝ (Fin n), (p.weights : Fin n → ℝ) = r ∧ (q.weights : Fin n → ℝ) = c ∧
        IsMaximinStrategy A (p.map I) ∧ IsMinimaxStrategy A (q.map J) := by
  intro B v r c hd hr hc hcol hrow
  obtain ⟨hval, p, q, ep, eq, hp, hq⟩ := optimal_of_positive_inverse_sums hn hd hr hc
  change matrixGameValue B = v at hval
  change (p.weights : Fin n → ℝ) = r at ep
  change (q.weights : Fin n → ℝ) = c at eq
  have form := formulas_of_full_support hn hd hp hq (fun i => ep ▸ hr i) (fun j => eq ▸ hc j)
  have hpa (j : Fin k) : v ≤ ((p.map I).weights ᵥ* A) j := by
    change v ≤ ∑ i, (p.map I).weights i * A i j
    rw [sum_map_weights]
    by_cases h : j ∈ Set.range J
    · obtain ⟨b, rfl⟩ := h
      exact hval ▸ (isMaximinStrategy_iff hn hn B p).mp hp b
    · simpa only [← ep] using hcol j h
  have haq (i : Fin m) : (A *ᵥ (q.map J).weights) i ≤ v := by
    change (∑ j, A i j * (q.map J).weights j) ≤ v
    simp_rw [mul_comm (A i _) _]
    rw [sum_map_weights]
    simp_rw [mul_comm (q.weights _) _]
    by_cases h : i ∈ Set.range I
    · obtain ⟨a, rfl⟩ := h
      exact hval ▸ (isMinimaxStrategy_iff hn hn B q).mp hq a
    · simpa only [← eq] using hrow i h
  have cert := matrixGameValue_eq_of_certificate _ _ hpa haq
  exact ⟨cert.1, hval, hval.symm.trans form.2.2.2.1, p, q, ep, eq, cert.2⟩

end MathlibExt.GameTheory.ShapleySnow
