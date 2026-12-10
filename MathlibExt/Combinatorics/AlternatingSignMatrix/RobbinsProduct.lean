/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import MathlibExt.Combinatorics.AlternatingSignMatrix.Basic

@[expose] public section

namespace MathlibExt.Combinatorics.AlternatingSignMatrix

open MathlibExt.Combinatorics.AlternatingSignMatrixWanted.Combinatorics.AlternatingSignMatrix
open Matrix Polynomial
open scoped BigOperators

/-!
# Robbins product arithmetic and principal specialization

The exponent sequence `e k = 3 ⌊k/2⌋ + (k mod 2)` lists `0, 1, 3, 4, …`; the ratio of the
difference products of `e` and of `0, …, 2n - 1` is `3 ^ (n (n - 1) / 2)` times the Robbins
product. A difference product of powers of `X` is `(X - 1) ^ (N (N - 1) / 2)` times a polynomial
whose value at `1` is the difference product of the exponents.
-/

/-- **Exponents of the Okada alternant.** For a natural number $k$, this is
$e(k) = 3 \lfloor k / 2 \rfloor + (k \bmod 2)$, so that $e(0), e(1), e(2), \dots$ is
$0, 1, 3, 4, 6, 7, \dots$. -/
def robbinsExponent (k : ℕ) : ℕ := 3 * (k / 2) + k % 2

private theorem robbinsExponent_two_mul (k : ℕ) : robbinsExponent (2 * k) = 3 * k := by
  unfold robbinsExponent; omega

private theorem robbinsExponent_two_mul_add_one (k : ℕ) :
    robbinsExponent (2 * k + 1) = 3 * k + 1 := by
  unfold robbinsExponent; omega

/-- A product over the pairs `i < j` of `Fin M` as an iterated product over ranges. -/
private theorem robbins_prod_Ioi_eq_prod_range {β : Type*} [CommMonoid β] (M : ℕ)
    (f : ℕ → ℕ → β) :
    ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, f i j = ∏ j ∈ Finset.range M, ∏ i ∈ Finset.range j, f i j := by
  rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun j => Finset.Iio j)
    (by intro x y; simp)]
  rw [← Fin.prod_univ_eq_prod_range (fun j => ∏ i ∈ Finset.range j, f i j) M]
  refine Finset.prod_congr rfl fun j _ => ?_
  calc ∏ i ∈ Finset.Iio j, f i j = ∏ i ∈ (Finset.Iio j).map Fin.valEmbedding, f i j := by
        rw [Finset.prod_map]; rfl
    _ = ∏ i ∈ Finset.range j, f i j := by
        rw [Fin.map_valEmbedding_Iio, Nat.Iio_eq_range]

/-- A product over `range (2 n)` grouped into consecutive pairs. -/
private theorem robbins_prod_range_two_mul {M : Type*} [CommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∏ i ∈ Finset.range (2 * n), g i = ∏ k ∈ Finset.range n, (g (2 * k) * g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, mul_assoc]

private theorem robbins_prod_range_sub (j : ℕ) :
    ∏ i ∈ Finset.range j, ((j : ℚ) - i) = (j.factorial : ℚ) := by
  calc ∏ i ∈ Finset.range j, ((j : ℚ) - i)
      = ∏ i ∈ Finset.range j, ((j : ℚ) - ((j - 1 - i : ℕ) : ℚ)) :=
        (Finset.prod_range_reflect (fun i : ℕ => (j : ℚ) - i) j).symm
    _ = ∏ i ∈ Finset.range j, ((i : ℚ) + 1) := Finset.prod_congr rfl fun i hi => by
        have := Finset.mem_range.1 hi
        rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 + i ≤ j)]
        push_cast; ring
    _ = (j.factorial : ℚ) := by exact_mod_cast Finset.prod_range_add_one_eq_factorial j

/-- The factor `(3m+2)(3m+3)(3m+4)(3m+3)` of one induction step. -/
private def robbinsStepFactor (m : ℕ) : ℚ :=
  (3 * m + 2) * (3 * m + 3) * (3 * m + 4) * (3 * m + 3)

private theorem robbins_prod_stepFactor (n : ℕ) :
    ∏ m ∈ Finset.range n, robbinsStepFactor m =
      ((3 * n + 1).factorial : ℚ) * 3 ^ n * (n.factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, show 3 * (n + 1) + 1 = 3 * n + 1 + 1 + 1 + 1 by ring]
    simp only [robbinsStepFactor, Nat.factorial_succ]
    push_cast; ring

private theorem robbins_step_exponent (n : ℕ) :
    (∏ i ∈ Finset.range (2 * n), ((robbinsExponent (2 * n) : ℚ) - robbinsExponent i)) *
        ∏ i ∈ Finset.range (2 * n + 1),
          ((robbinsExponent (2 * n + 1) : ℚ) - robbinsExponent i) =
      ((3 * n + 1).factorial : ℚ) * 3 ^ n * (n.factorial : ℚ) := by
  have h1 : ((robbinsExponent (2 * n + 1) : ℚ) - robbinsExponent (2 * n)) = 1 := by
    rw [robbinsExponent_two_mul, robbinsExponent_two_mul_add_one]; push_cast; ring
  rw [Finset.prod_range_succ (fun i => ((robbinsExponent (2 * n + 1) : ℚ) - robbinsExponent i))
      (2 * n), h1, mul_one, robbins_prod_range_two_mul, robbins_prod_range_two_mul,
    ← Finset.prod_mul_distrib, ← robbins_prod_stepFactor n,
    ← Finset.prod_range_reflect robbinsStepFactor n]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  simp only [robbinsExponent_two_mul, robbinsExponent_two_mul_add_one, robbinsStepFactor]
  rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 + k ≤ n)]
  push_cast; ring

private theorem robbinsProduct_succ_mul (n : ℕ) :
    robbinsProduct (n + 1) * ((2 * n).factorial * (2 * n + 1).factorial : ℚ) =
      robbinsProduct n * ((3 * n + 1).factorial * n.factorial : ℚ) := by
  unfold robbinsProduct
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib,
    Finset.prod_range_succ (fun k => ((3 * k + 1).factorial : ℚ)),
    Finset.prod_range_succ (fun k => ((n + 1 + k).factorial : ℚ)),
    show n + 1 + n = 2 * n + 1 by ring]
  have hD : (∏ k ∈ Finset.range n, ((n + 1 + k).factorial : ℚ)) =
      (∏ k ∈ Finset.range n, ((n + k).factorial : ℚ)) * (2 * n).factorial / n.factorial := by
    have h1 := Finset.prod_range_succ (fun k => ((n + k).factorial : ℚ)) n
    rw [Finset.prod_range_succ'] at h1
    have h2 : ∏ k ∈ Finset.range n, ((n + (k + 1)).factorial : ℚ) =
        ∏ k ∈ Finset.range n, ((n + 1 + k).factorial : ℚ) :=
      Finset.prod_congr rfl fun k _ => by rw [show n + (k + 1) = n + 1 + k by ring]
    rw [h2, add_zero] at h1
    rw [eq_div_iff (by positivity), two_mul, h1]
  have hDne : (∏ k ∈ Finset.range n, ((n + k).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => by positivity
  rw [hD]
  field_simp

private theorem robbins_triangle_succ (n : ℕ) :
    (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rw [Nat.add_sub_cancel]
  rcases n with _ | m
  · rfl
  · rw [show (m + 1 + 1) * (m + 1) = (m + 1) * (m + 1 - 1) + (m + 1) * 2 by
      rw [Nat.add_sub_cancel]; ring, Nat.add_mul_div_right _ _ two_pos]

/-- `∑_{i : Fin N} #(Ioi i) = N (N - 1) / 2`. -/
private theorem robbins_sum_card_Ioi (N : ℕ) :
    ∑ i : Fin N, (Finset.Ioi i).card = N * (N - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => N - 1 - i) N, Finset.sum_range_reflect (fun i => i) N,
    Finset.sum_range_id]

/-- **Difference products and the Robbins product.** For every natural number $n$, with $e$
the exponent sequence `robbinsExponent`, the rational numbers satisfy
$$\prod_{0 \le i < j < 2n} \big(e(j) - e(i)\big)
  = 3^{n(n-1)/2} \cdot R(n) \cdot \prod_{0 \le i < j < 2n} (j - i),$$
where $R(n)$ is the Robbins product `robbinsProduct n`. -/
theorem prod_robbinsExponent_sub (n : ℕ) :
    (∏ i : Fin (2 * n), ∏ j ∈ Finset.Ioi i,
        ((robbinsExponent j : ℚ) - robbinsExponent i)) =
      3 ^ (n * (n - 1) / 2) * robbinsProduct n *
        ∏ i : Fin (2 * n), ∏ j ∈ Finset.Ioi i, ((j : ℚ) - (i : ℚ)) := by
  rw [robbins_prod_Ioi_eq_prod_range (2 * n)
      (fun i j => ((robbinsExponent j : ℚ) - robbinsExponent i)),
    robbins_prod_Ioi_eq_prod_range (2 * n) (fun i j => ((j : ℚ) - (i : ℚ)))]
  simp only [robbins_prod_range_sub]
  induction n with
  | zero => simp [robbinsProduct]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      Finset.prod_range_succ (fun j => ∏ i ∈ Finset.range j,
        ((robbinsExponent j : ℚ) - robbinsExponent i)) (2 * n + 1),
      Finset.prod_range_succ (fun j => ∏ i ∈ Finset.range j,
        ((robbinsExponent j : ℚ) - robbinsExponent i)) (2 * n),
      Finset.prod_range_succ (fun j => (j.factorial : ℚ)) (2 * n + 1),
      Finset.prod_range_succ (fun j => (j.factorial : ℚ)) (2 * n),
      mul_assoc _ (∏ i ∈ Finset.range (2 * n), _), robbins_step_exponent, ih,
      robbins_triangle_succ, pow_add]
    linear_combination (-(3 ^ (n * (n - 1) / 2) * 3 ^ n *
      ∏ j ∈ Finset.range (2 * n), (j.factorial : ℚ))) * robbinsProduct_succ_mul n

/-- **Principal specialization of a difference product.** For a commutative ring $K$ and a
strictly increasing $e : \{0, \dots, N-1\} \to \mathbb{N}$, there is a polynomial $g \in K[X]$
with
$$\prod_{0 \le i < j < N} \big(X^{e(j)} - X^{e(i)}\big) = (X - 1)^{N(N-1)/2} \, g
\quad\text{and}\quad g(1) = \prod_{0 \le i < j < N} \big(e(j) - e(i)\big),$$
the last product computed in $K$. -/
theorem prod_X_pow_sub_X_pow {K : Type*} [CommRing K] {N : ℕ} (e : Fin N → ℕ) (he : StrictMono e) :
    ∃ g : K[X], (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X : K[X]) ^ e j - X ^ e i)) =
        (X - 1) ^ (N * (N - 1) / 2) * g ∧
      g.eval 1 = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((e j : K) - e i) := by
  refine ⟨∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
    ((X : K[X]) ^ e i * ∑ t ∈ Finset.range (e j - e i), X ^ t), ?_, ?_⟩
  · have key : ∀ i j : Fin N, i < j → (X : K[X]) ^ e j - X ^ e i =
        (X - 1) * (X ^ e i * ∑ t ∈ Finset.range (e j - e i), X ^ t) := by
      intro i j hij
      rw [mul_left_comm, mul_comm (X - 1), geom_sum_mul, mul_sub, ← pow_add,
        Nat.add_sub_cancel' (he hij).le, mul_one]
    calc ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X : K[X]) ^ e j - X ^ e i)
        = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
            ((X - 1) * (X ^ e i * ∑ t ∈ Finset.range (e j - e i), X ^ t)) :=
          Finset.prod_congr rfl fun i _ =>
            Finset.prod_congr rfl fun j hj => key i j (Finset.mem_Ioi.1 hj)
      _ = (X - 1) ^ (N * (N - 1) / 2) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
            ((X : K[X]) ^ e i * ∑ t ∈ Finset.range (e j - e i), X ^ t) := by
          rw [← robbins_sum_card_Ioi N, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  · simp only [eval_prod, eval_mul, eval_pow, eval_X, one_pow, one_mul]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    simp [Nat.cast_sub (he (Finset.mem_Ioi.1 hj)).le]

end MathlibExt.Combinatorics.AlternatingSignMatrix
