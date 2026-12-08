/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Functions polynomial of bounded degree along lines are polynomial functions

Let `V` be a vector space over an infinite field `K` and `f : V → K` a function whose restriction
to every line, `x ↦ f (x • v + w)`, is a polynomial of degree at most `d`. Then `f` is a polynomial
function: on every affine family `x ↦ ∑ i, x i • v i + w` it is given by a multivariate polynomial
of degree at most `d` in each variable
(`MetaMathlibExt.exists_mvPolynomial_eval_eq_of_forall_line`). This is Lemma 10.12 of Milne's
notes on abelian varieties, with the degree bound that its proof uses.
-/

set_option autoImplicit false

@[expose] public section

namespace MetaMathlibExt

open MvPolynomial

variable {K : Type*} [Field K]

/-- A polynomial in the variable `0` has degree at most its degree in `0` and degree `0` in the
other variables. -/
private theorem degreeOf_aeval_X_zero_le {n : ℕ} (L : Polynomial K) (j : Fin (n + 1)) :
    degreeOf j (Polynomial.aeval (X 0 : MvPolynomial (Fin (n + 1)) K) L) ≤
      if j = 0 then L.natDegree else 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [smul_eq_C_mul]
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans ?_)
  have hi' : i ≤ L.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [degreeOf_X]
  split_ifs <;> simp [hi']

/-- A polynomial renamed along `Fin.succ` does not involve the variable `0`. -/
private theorem degreeOf_zero_rename_succ {n : ℕ} (P : MvPolynomial (Fin n) K) :
    degreeOf (0 : Fin (n + 1)) (rename Fin.succ P) = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.2 fun m hm => ?_)
  rw [support_rename_of_injective (Fin.succ_injective n)] at hm
  obtain ⟨m', -, rfl⟩ := Finset.mem_image.1 hm
  exact (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ => Fin.succ_ne_zero k hk).le

/-- Evaluating a polynomial in the variable `0` evaluates it at the `0`-th coordinate. -/
private theorem eval_aeval_X_zero {n : ℕ} (p : Polynomial K) (y : Fin (n + 1) → K) :
    eval y (Polynomial.aeval (X 0 : MvPolynomial (Fin (n + 1)) K) p) = p.eval (y 0) := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial k a h => simp_all [pow_succ]

/-- **Functions polynomial of bounded degree along lines are polynomial functions** (Milne,
Lemma 10.12, with the degree bound its proof uses). Let `V` be a vector space over an infinite
field `K`, let `d` be a natural number, and let `f : V → K` be a function such that for all
`v w : V` the function `x ↦ f (x • v + w)` on `K` is given by a polynomial in `K[X]` of degree at
most `d`. Then for every finite family `v : Fin n → V` and every `w : V` there is a polynomial
`P ∈ K[X₀, …, Xₙ₋₁]`, of degree at most `d` in each variable, with
`f (∑ i, x i • v i + w) = P(x)` for all `x : Fin n → K`.

The proof is Milne's induction on `n`: the hypothesis for the line through `v 0` writes
`f (x₀ • v 0 + u)` as a polynomial of degree at most `d` in `x₀`, and Lagrange interpolation at
`d + 1` distinct points of `K` writes its coefficients through the values at those points, which
are polynomial in the other coordinates by induction.

Source: J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), Chapter I, §10, the
definition of polynomial functions and Lemma 10.12 with its proof, p. 47. Milne states the lemma
without the bound `d`; his proof writes each restriction with one degree `d`, and its application
to the degree on `End⁰(A)` has the bound `2g`. -/
theorem exists_mvPolynomial_eval_eq_of_forall_line [Infinite K] {V : Type*} [AddCommGroup V]
    [Module K V] (d : ℕ) (f : V → K)
    (hf : ∀ v w : V, ∃ p : Polynomial K, p.natDegree ≤ d ∧ ∀ x : K, f (x • v + w) = p.eval x)
    (n : ℕ) (v : Fin n → V) (w : V) :
    ∃ P : MvPolynomial (Fin n) K, (∀ i, P.degreeOf i ≤ d) ∧
      ∀ x : Fin n → K, f (∑ i, x i • v i + w) = MvPolynomial.eval x P := by
  classical
  induction n generalizing w with
  | zero =>
    refine ⟨C (f w), fun i => i.elim0, fun x => ?_⟩
    simp
  | succ n ih =>
    let c : Fin (d + 1) → K := fun j => Infinite.natEmbedding K j
    have hc : Function.Injective c := fun a b h => Fin.ext ((Infinite.natEmbedding K).injective h)
    choose P hPdeg hPeval using fun j : Fin (d + 1) => ih (fun i => v i.succ) (c j • v 0 + w)
    let L : Fin (d + 1) → Polynomial K := Lagrange.basis Finset.univ c
    have hL : ∀ j, (L j).natDegree = d := fun j => by
      simp [L, Lagrange.natDegree_basis (Set.injOn_of_injective hc) (Finset.mem_univ j)]
    refine ⟨∑ j, Polynomial.aeval (X 0) (L j) * rename Fin.succ (P j), fun i => ?_, fun x => ?_⟩
    · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (degreeOf_mul_le _ _ _).trans ?_
      have h1 := degreeOf_aeval_X_zero_le (L j) i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · simp only [↓reduceIte, hL j] at h1
        rw [degreeOf_zero_rename_succ]
        omega
      · simp only [Fin.succ_ne_zero, ↓reduceIte] at h1
        rw [degreeOf_rename_of_injective (Fin.succ_injective n)]
        have := hPdeg j k
        omega
    · obtain ⟨q, hqdeg, hq⟩ := hf (v 0) (∑ i : Fin n, x i.succ • v i.succ + w)
      have hqi : q = Lagrange.interpolate Finset.univ c (fun j => q.eval (c j)) := by
        refine Lagrange.eq_interpolate (Set.injOn_of_injective hc) ?_
        rw [Finset.card_univ, Fintype.card_fin]
        exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hqdeg)
      have key : f (∑ i, x i • v i + w) = q.eval (x 0) := by
        rw [← hq, Fin.sum_univ_succ, add_assoc]
      rw [key, hqi, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul, eval_aeval_X_zero, eval_rename,
        mul_comm]
      congr 1
      rw [← hq (c j), show (x ∘ Fin.succ) = fun i => x i.succ from rfl, ← hPeval j]
      congr 1
      abel

end MetaMathlibExt
