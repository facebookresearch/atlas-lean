/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Polynomial.Lagrange
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Divided differences

For distinct real nodes, the coefficient at the degree bound of each prefix interpolant
is the corresponding coefficient in Newton's form of the full Lagrange interpolant.

## References

* Doron Levy, *Introduction to Numerical Analysis*, lecture notes, University of Maryland,
  January 4, 2021, §3.3, §3.5 item 3 (3.22), and §3.6 (3.23)–(3.24).
  <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
-/

public section

open Finset Polynomial
open scoped Polynomial

namespace Lagrange

variable {n : ℕ} {x : Fin (n + 1) → ℝ}

-- Extending a prefix changes its interpolant by a multiple of the old nodal polynomial.
private theorem interpolate_Iic_eq_add (hx : Function.Injective x) (r : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) :
    interpolate (Iic j) x r = interpolate (Iio j) x r +
      C ((interpolate (Iic j) x r).coeff j.val) * nodal (Iio j) x := by
  let p := interpolate (Iio j) x r
  let w := nodal (Iio j) x
  let a := (r j - p.eval (x j)) / w.eval (x j)
  have hp : p.degree < (j.val : WithBot ℕ) := by
    simpa only [Fin.card_Iio, Nat.cast_withBot] using
      degree_interpolate_lt r (hx.injOn : Set.InjOn x (Iio j : Set (Fin (n + 1))))
  have hw : w.degree = (j.val : WithBot ℕ) := by
    simp [w, Nat.cast_withBot]
  have hw₀ : w.eval (x j) ≠ 0 :=
    eval_nodal_not_at_node fun i hi h => (ne_of_lt (mem_Iio.mp hi)) (hx h).symm
  have hstep : interpolate (Iic j) x r = p + C a * w := by
    symm
    apply eq_interpolate_of_eval_eq r hx.injOn
    · rw [Fin.card_Iic, Nat.cast_withBot]
      apply lt_of_le_of_lt (degree_add_le _ _)
      apply lt_of_le_of_lt (max_le hp.le ?_) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
      simpa only [zero_add] using degree_mul_le_of_le (p := C a) degree_C_le hw.le
    · intro i hi
      rw [eval_add, eval_mul, eval_C]
      rw [← insert_Iio] at hi
      rcases mem_insert.mp hi with rfl | hi
      · dsimp only [a]
        rw [mul_comm, mul_div_cancel₀ _ hw₀, add_sub_cancel]
      · rw [eval_nodal_at_node hi, mul_zero, add_zero]
        exact eval_interpolate_at_node r hx.injOn hi
  have hcoeff : (interpolate (Iic j) x r).coeff j.val = a := by
    have hw₁ : w.coeff j.val = 1 := by
      simpa only [w, natDegree_nodal, Fin.card_Iio] using
        (nodal_monic (s := Iio j) (v := x)).coeff_natDegree
    rw [hstep, coeff_add, coeff_eq_zero_of_degree_lt hp, coeff_C_mul, hw₁, zero_add, mul_one]
  rw [hcoeff, hstep]

private theorem interpolate_Iic_eq_newton (hx : Function.Injective x) (r : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) :
    interpolate (Iic j) x r =
      ∑ k ∈ Iic j, C ((interpolate (Iic k) x r).coeff k.val) * nodal (Iio k) x := by
  induction j using Fin.induction with
  | zero =>
    nth_rewrite 1 [interpolate_Iic_eq_add hx]
    conv_rhs => rw [← insert_Iio, sum_insert notMem_Iio_self]
    have h : Iio (0 : Fin (n + 1)) = ∅ := Iio_bot
    simp only [h, interpolate_empty, sum_empty, zero_add, add_zero]
  | succ j ih =>
    nth_rewrite 1 [interpolate_Iic_eq_add hx]
    have h : Iio j.succ = Iic j.castSucc := by
      ext i
      simp only [mem_Iio, mem_Iic, Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    conv_rhs => rw [← insert_Iio, sum_insert notMem_Iio_self]
    rw [h, ih, add_comm]

/-- **Divided differences.** For distinct real nodes $x_0, \ldots, x_n$ and any real
function $f$, the $j$-th divided difference $a_j$ ($0 \le j \le n$) is the coefficient
of $X^j$ in the polynomial of degree at most $j$ interpolating $f$ on $x_0, \ldots, x_j$.
The same coefficients give Newton's form of the full Lagrange interpolant at every $t$:
$\sum_{j=0}^n a_j \prod_{i<j}(t-x_i)$. The product for $j=0$ is $1$.

See Doron Levy, *Introduction to Numerical Analysis* (January 4, 2021), §3.3,
§3.5 item 3 (3.22), and §3.6 (3.23)–(3.24). -/
noncomputable def dividedDifferences (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (f : ℝ → ℝ) :
    {a : Fin (n + 1) → ℝ //
      (∀ (j : Fin (n + 1)) (Q : ℝ[X]), Q.degree ≤ (j.val : WithBot ℕ) →
        (∀ i ≤ j, Q.eval (x i) = f (x i)) → a j = Q.coeff j.val) ∧
      (∀ t : ℝ, evalInterpolant x f t = ∑ j, a j * ∏ i ∈ Iio j, (t - x i))} := by
  refine ⟨fun j => (interpolate (Iic j) x (f ∘ x)).coeff j.val, ?_, ?_⟩
  · intro j Q hdeg heval
    have h : Q = interpolate (Iic j) x (f ∘ x) := by
      apply eq_interpolate_of_eval_eq _ hx.injOn
      · rw [Fin.card_Iic, Nat.cast_withBot]
        exact hdeg.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
      · exact fun i hi => heval i (mem_Iic.mp hi)
    exact congrArg (fun p : ℝ[X] => p.coeff j.val) h.symm
  · intro t
    have h := interpolate_Iic_eq_newton hx (f ∘ x) (Fin.last n)
    rw [← Fin.top_eq_last, Iic_top] at h
    have heval : evalInterpolant x f t = (interpolate univ x (f ∘ x)).eval t := by
      simp only [evalInterpolant, evalBasis, interpolate_apply, eval_finsetSum, eval_mul,
        eval_C, Function.comp_apply]
    rw [heval, h]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_nodal]

/-- **Zeroth divided difference.** For a nonempty tuple of distinct real nodes and any real
function $f$, the zeroth divided difference is $f(x_0)$. -/
theorem dividedDifferences_zero (x : Fin (n + 1) → ℝ) (hx : Function.Injective x)
    (f : ℝ → ℝ) : (dividedDifferences x hx f).val 0 = f (x 0) := by
  refine ((dividedDifferences x hx f).property.1 0 (C (f (x 0))) degree_C_le ?_).trans ?_
  · intro i hi
    have hi₀ : i = 0 := le_antisymm hi (Fin.zero_le i)
    simp [hi₀]
  · simp

/-- **First divided difference.** For a tuple of at least two distinct real nodes and any real
function $f$, the first divided difference is $(f(x_1) - f(x_0))/(x_1 - x_0)$. -/
theorem dividedDifferences_one (x : Fin (n + 2) → ℝ) (hx : Function.Injective x)
    (f : ℝ → ℝ) : (dividedDifferences x hx f).val 1 = (f (x 1) - f (x 0)) / (x 1 - x 0) := by
  let a := (f (x 1) - f (x 0)) / (x 1 - x 0)
  have hne : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr fun h => by
    have heq : (1 : ℕ) = 0 := congrArg Fin.val (hx h)
    omega
  refine ((dividedDifferences x hx f).property.1 1
    (C (f (x 0) - a * x 0) + C a * X) ?_ ?_).trans ?_
  · exact degree_add_le_of_le
      (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le 1))) (degree_C_mul_X_le a)
  · intro i hi
    have h : i.val ≤ 1 := hi
    have h' : i.val = 0 ∨ i.val = 1 := by omega
    have hi' : i = 0 ∨ i = 1 := h'.imp Fin.ext Fin.ext
    rcases hi' with rfl | rfl
    · simp [eval_add, eval_mul]
    · simp only [eval_add, eval_mul, eval_C, eval_X]
      calc
        f (x 0) - a * x 0 + a * x 1 = f (x 0) + a * (x 1 - x 0) := by
          rw [mul_sub, sub_add_eq_add_sub, add_sub_assoc]
        _ = f (x 1) := by
          dsimp only [a]
          rw [div_mul_cancel₀ _ hne, add_sub_cancel]
  · simp [coeff_C, a]

end Lagrange
