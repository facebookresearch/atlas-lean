/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Hankel
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Unitriangular diagonalization of the weighted Motzkin Hankel matrix

Let $T$ be the weighted one-step transfer acting on functions of the current height and
let $e_0$ be the indicator of height zero. The excursion moments are $(T^r e_0)(0)$.
The monic three-term recurrence produces polynomials $p_i$ for which evaluation at $T$
selects row $i$ at the starting height and isolates column $i$ on $e_0$. This diagonalizes
the full Hankel matrix of the moments, without dividing by any step weight.
-/

open Polynomial Matrix Finset

namespace MotzkinGram

variable {R : Type*} [CommRing R]

-- One-step transfer acting on functions of the current height, with no step below zero.
private noncomputable def transfer (b l : ℕ → R) : Module.End R (ℕ → R) where
  toFun g h := g (h + 1) + b h * g h + (match h with | 0 => 0 | k + 1 => l (k + 1) * g k)
  map_add' f g := by funext h; cases h <;> simp [mul_add] <;> ring
  map_smul' c g := by funext h; cases h <;> simp [mul_add] <;> ring

private abbrev start (j : ℕ) : R := if j = 0 then 1 else 0

private noncomputable abbrev evalT (b l : ℕ → R) (p : R[X]) := Polynomial.aeval (transfer b l) p

/-- **Motzkin recurrence polynomials.**

The row polynomial $p_i$ of the monic three-term recurrence with level weights $b_i$ and
down weights $\lambda_i$: $p_0=1$, $p_1=X-b_0$, and
$p_{i+1}=(X-b_i)p_i-\lambda_i p_{i-1}$ for $i\ge1$.

Source: A. R. Miller and D. Stanton, *Orthogonal polynomials and Smith normal form*, Monatshefte
für Mathematik 187 (2018), no. 1, 125–145 ([DOI](https://doi.org/10.1007/s00605-017-1082-6)),
read in [arXiv:1704.03539v1, §3, Eq. (2), p. 2](https://arxiv.org/pdf/1704.03539v1#page=2). -/
@[expose] public noncomputable def recurrencePolynomial (b l : ℕ → R) : ℕ → R[X]
  | 0 => 1
  | 1 => X - C (b 0)
  | k + 2 => (X - C (b (k + 1))) * recurrencePolynomial b l (k + 1) -
      C (l (k + 1)) * recurrencePolynomial b l k

/-- **Weight of a Motzkin step word.**

Read the word from left to right, starting at height $h$ and ending at zero.
The letters $0,1,2$ denote an up-step of weight one, a level step of weight $b_h$, and a
down-step of weight $\lambda_h$ from its departure height. A descent below zero or a nonzero
final height contributes zero. In particular, the unused value $\lambda_0$ has no effect.

Source: A. R. Miller and D. Stanton, *Orthogonal polynomials and Smith normal form*, Monatshefte
für Mathematik 187 (2018), no. 1, 125–145 ([DOI](https://doi.org/10.1007/s00605-017-1082-6)),
read in [arXiv:1704.03539v1, §3.1, Eq. (3), p. 2](https://arxiv.org/pdf/1704.03539v1#page=2).
Encoding the steps by three letters and assigning zero to invalid words is done here. -/
@[expose] public def wordWeight (b l : ℕ → R) (h : ℕ) : List (Fin 3) → R
  | [] => if h = 0 then 1 else 0
  | s :: w =>
    if s = 0 then wordWeight b l (h + 1) w
    else if s = 1 then b h * wordWeight b l h w
    else match h with
      | 0 => 0
      | k + 1 => l (k + 1) * wordWeight b l k w

/-- **Weighted Motzkin excursion moments.**

The length-$r$ moment is the sum of the step-weight products over all length-$r$
nonnegative paths from height zero back to zero. The empty path has weight one.

Source: A. R. Miller and D. Stanton, *Orthogonal polynomials and Smith normal form*, Monatshefte
für Mathematik 187 (2018), no. 1, 125–145 ([DOI](https://doi.org/10.1007/s00605-017-1082-6)),
read in [arXiv:1704.03539v1, Eqs. (3)–(4), pp. 2–3](https://arxiv.org/pdf/1704.03539v1#page=2).
The finite sum over all words uses the zero contribution of every non-excursion. -/
@[expose] public def moment (b l : ℕ → R) (r : ℕ) : R :=
  ∑ w : Fin r → Fin 3, wordWeight b l 0 (List.ofFn w)

private theorem sum_wordWeight_eq_transfer (b l : ℕ → R) (r h : ℕ) :
    (∑ w : Fin r → Fin 3, wordWeight b l h (List.ofFn w)) =
      ((transfer b l) ^ r) (start (R := R)) h := by
  induction r generalizing h with
  | zero => simp [wordWeight, start]
  | succ r ih =>
    -- Split a word into its first letter and its length-`r` tail.
    rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => Fin 3)).sum_comp
      (fun w => wordWeight b l h (List.ofFn w)), Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fin.consEquiv_apply, List.ofFn_cons]
    rw [pow_succ', mul_apply_eq_comp]
    cases h <;> simp [wordWeight, ← Finset.mul_sum, ih, transfer]

/- The transfer acts on functions of the starting height; applying it `r` times to the
indicator of terminal height zero and evaluating at zero sums all length-`r` excursions. -/
private theorem moment_eq_transfer (b l : ℕ → R) (r : ℕ) :
    moment b l r = ((transfer b l) ^ r) (start (R := R)) 0 :=
  sum_wordWeight_eq_transfer b l r 0

private lemma evalT_shift (b l : ℕ → R) (c : R) (g : ℕ → R) (h : ℕ) :
    evalT b l (X - C c) g h = transfer b l g h - c * g h := by
  simp only [evalT, map_sub, aeval_X, aeval_C]
  rfl

/- The zeroth row of the `i`-th polynomial in the transfer operator selects height `i`. -/
private theorem row_action (b l : ℕ → R) (i : ℕ) (g : ℕ → R) :
    evalT b l (recurrencePolynomial b l i) g 0 = g i := by
  induction i using Nat.twoStepInduction generalizing g with
  | zero => simp [recurrencePolynomial, evalT]
  | one => simp [recurrencePolynomial, transfer]
  | more k ih₀ ih₁ =>
    -- Commute the first product in the polynomial ring, not in the endomorphism ring.
    rw [recurrencePolynomial, mul_comm (X - C _) (recurrencePolynomial b l (k + 1))]
    rw [evalT, map_sub, map_mul, map_mul, aeval_C]
    change evalT b l (recurrencePolynomial b l (k + 1)) (evalT b l (X - C _) g) 0 -
      l (k + 1) * evalT b l (recurrencePolynomial b l k) g 0 = _
    rw [ih₀, ih₁, evalT_shift]
    change g (k + 2) + b (k + 1) * g (k + 1) + l (k + 1) * g k - _ - _ = _
    ring

/- The zeroth column of the `j`-th polynomial is supported at height `j`, with weight
`l 1 * ... * l j`. -/
private theorem col_action (b l : ℕ → R) (j h : ℕ) :
    evalT b l (recurrencePolynomial b l j) (start (R := R)) h =
      if h = j then ∏ k ∈ Finset.range j, l (k + 1) else 0 := by
  induction j using Nat.twoStepInduction generalizing h with
  | zero => simp [recurrencePolynomial, evalT, start]
  | one =>
    rw [recurrencePolynomial, evalT_shift]
    cases h with
    | zero => simp [transfer, start]
    | succ s => cases s <;> simp [transfer, start]
  | more j ih₀ ih₁ =>
    rw [recurrencePolynomial]
    rw [evalT, map_sub, map_mul, map_mul, aeval_C]
    change evalT b l (X - C (b (j + 1))) (evalT b l (recurrencePolynomial b l (j + 1)) start) h -
      l (j + 1) * evalT b l (recurrencePolynomial b l j) start h = _
    rw [evalT_shift, ih₀]
    cases h with
    | zero =>
      cases j <;> simp [transfer, ih₁]
    | succ s =>
      -- Only the two neighboring heights and the diagonal can contribute.
      simp only [transfer, LinearMap.coe_mk, AddHom.coe_mk, ih₁, Nat.add_right_cancel_iff]
      split_ifs <;> first | omega | (subst_vars; simp_all [Finset.prod_range_succ, mul_comm])

section

variable [Nontrivial R] (b l : ℕ → R)

/- The linear factor raises the degree by one; the correction term has degree at most `k`. -/
private theorem row_isMonicOfDegree : ∀ i : ℕ, (recurrencePolynomial b l i).IsMonicOfDegree i
  | 0 => by simp [recurrencePolynomial]
  | 1 => isMonicOfDegree_X_sub_one (b 0)
  | k + 2 => by
    rw [recurrencePolynomial]
    have h : ((X - C (b (k + 1))) * recurrencePolynomial b l (k + 1)).IsMonicOfDegree (k + 2) := by
      simpa only [Nat.one_add] using
        (isMonicOfDegree_X_sub_one (b (k + 1))).mul (row_isMonicOfDegree (k + 1))
    apply h.sub
    calc
      _ ≤ (recurrencePolynomial b l k).natDegree := natDegree_C_mul_le ..
      _ = k := (row_isMonicOfDegree k).natDegree_eq
      _ < k + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_self k)

private theorem row_monic (i : ℕ) : (recurrencePolynomial b l i).Monic :=
  (row_isMonicOfDegree b l i).monic

private theorem row_natDegree (i : ℕ) : (recurrencePolynomial b l i).natDegree = i :=
  (row_isMonicOfDegree b l i).natDegree_eq

/- Row `i` lists the coefficients of the `i`-th polynomial in increasing powers of `X`. -/
private noncomputable abbrev rowCoeffMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ (recurrencePolynomial b l i.val).coeff j.val

private theorem rowCoeffMatrix_isLowerTriangular (n : ℕ) :
    (rowCoeffMatrix b l n).IsLowerTriangular := by
  intro i j hij
  apply coeff_eq_zero_of_natDegree_lt
  rwa [row_natDegree]

private theorem row_coeff_self (i : ℕ) : (recurrencePolynomial b l i).coeff i = 1 := by
  simpa only [row_natDegree] using (row_monic b l i).coeff_natDegree

private theorem rowCoeffMatrix_apply_diag {n : ℕ} (i : Fin (n + 1)) :
    rowCoeffMatrix b l n i i = 1 :=
  row_coeff_self b l i.val

private theorem rowCoeffMatrix_det (n : ℕ) : (rowCoeffMatrix b l n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (rowCoeffMatrix_isLowerTriangular b l n)]
  exact Finset.prod_eq_one fun i _ ↦ rowCoeffMatrix_apply_diag b l i

end

private lemma coeff_eval_transfer {N : ℕ} (b l : ℕ → R) (p : R[X]) (hp : p.natDegree < N) :
    evalT b l p = ∑ i : Fin N, p.coeff i.val • transfer b l ^ i.val := by
  classical
  have hm := congrArg (Polynomial.aeval (transfer b l)) (p.as_sum_range_C_mul_X_pow' hp)
  rw [map_sum] at hm
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i • transfer b l ^ i) N]
  refine hm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

private lemma hankel_pairing {N : ℕ} (b l : ℕ → R) (μ : ℕ → R)
    (hm : ∀ k, μ k = ((transfer b l ^ k) (start (R := R))) 0)
    (p q : R[X]) (hp : p.natDegree < N) (hq : q.natDegree < N) :
    (evalT b l p ((evalT b l q) (start (R := R)))) 0 =
      ∑ j : Fin N, (∑ i : Fin N, p.coeff i.val * μ (i.val + j.val)) * q.coeff j.val := by
  classical
  let T := transfer b l
  have he : evalT b l q start = ∑ j : Fin N, q.coeff j.val • (T ^ j.val) start := by
    rw [coeff_eval_transfer b l q hq, LinearMap.sum_apply]
    rfl
  rw [he, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, coeff_eval_transfer b l p hp,
    LinearMap.sum_apply, Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hm, pow_add]
  rfl

private lemma matrix_pairing {n : ℕ} (b l : ℕ → R) (μ : ℕ → R)
    (hm : ∀ k, μ k = ((transfer b l ^ k) (start (R := R))) 0)
    (hdeg : ∀ k, (recurrencePolynomial b l k).natDegree = k)
    (row : ∀ i g, (evalT b l (recurrencePolynomial b l i) g) 0 = g i)
    (col : ∀ j h, (evalT b l (recurrencePolynomial b l j) (start (R := R))) h =
      if h = j then ∏ t ∈ Finset.range j, l (t + 1) else 0) :
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      Matrix.of fun i j ↦ (recurrencePolynomial b l i.val).coeff j.val
    P * Matrix.hankelFin (n + 1) μ * Pᵀ =
      Matrix.diagonal (fun i : Fin (n + 1) ↦ ∏ t ∈ Finset.range i.val, l (t + 1)) := by
  intro P
  ext i j
  have hi : (recurrencePolynomial b l i.val).natDegree < n + 1 := by simpa only [hdeg] using i.isLt
  have hj : (recurrencePolynomial b l j.val).natDegree < n + 1 := by simpa only [hdeg] using j.isLt
  change (∑ v : Fin (n + 1),
    (∑ u : Fin (n + 1), (recurrencePolynomial b l i.val).coeff u.val * μ (u.val + v.val)) *
      (recurrencePolynomial b l j.val).coeff v.val) = _
  rw [← hankel_pairing b l μ hm _ _ hi hj, row, col]
  by_cases h : i = j
  · subst j
    simp
  · have hn : i.val ≠ j.val := fun hv ↦ h (Fin.ext hv)
    simp [h, hn]

/-- **Lower unitriangular congruence for the weighted Motzkin Hankel matrix.**

Let $R$ be a nontrivial commutative ring. Give each up-step weight one, each level step at
height $h$ weight $b_h\in R$, and each down-step from height $h$ weight $\lambda_h\in R$.
Let $\mu_r$ be the sum of weights of length-$r$ Motzkin excursions. Define $p_0=1$, $p_1=X-b_0$,
and $p_{i+1}=(X-b_i)p_i-\lambda_i p_{i-1}$ for $i\ge1$. For $0\le i,j\le n$, set
$H_{ij}=\mu_{i+j}$ and let $P_{ij}$ be the coefficient of $X^j$ in $p_i$. Then $P$ is lower
triangular with diagonal entries one and determinant one. The congruence $PHP^{\mathsf T}$ is
diagonal with entry $\lambda_1\cdots\lambda_i$ at index $i$ (empty product one). No weight
is required to be nonzero or invertible.

Source: A. R. Miller and D. Stanton, *Orthogonal polynomials and Smith normal form*, Monatshefte
für Mathematik 187 (2018), no. 1, 125–145 ([DOI](https://doi.org/10.1007/s00605-017-1082-6)),
read in [arXiv:1704.03539v1, Theorem 1, Eq. (6), p. 3](https://arxiv.org/pdf/1704.03539v1#page=3).
The source exhibits the congruence over the universal integer polynomial ring. Its extension by
specialization to a nontrivial commutative ring and the transfer-operator proof are given here. -/
public theorem hankel_unitriangular_congruence [Nontrivial R] (b l : ℕ → R) (n : ℕ) :
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      Matrix.of fun i j ↦ (recurrencePolynomial b l i.val).coeff j.val
    P.IsLowerTriangular ∧ (∀ i, P i i = 1) ∧ P.det = 1 ∧
      P * Matrix.hankelFin (n + 1) (moment b l) * Pᵀ =
        Matrix.diagonal (fun i : Fin (n + 1) ↦ ∏ k ∈ Finset.range i.val, l (k + 1)) :=
  ⟨rowCoeffMatrix_isLowerTriangular b l n, rowCoeffMatrix_apply_diag b l, rowCoeffMatrix_det b l n,
    matrix_pairing b l _ (moment_eq_transfer b l) (row_natDegree b l) (row_action b l)
      (col_action b l)⟩

end MotzkinGram
