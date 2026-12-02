/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Polynomial.DividedDifferences

import Mathlib.Tactic.Ring

/-!
# Recursion for divided differences

The divided difference on a tuple of distinct real nodes is the difference of the
suffix and prefix divided differences divided by the last node minus the first.
The proof adapts Levy's interpolation argument: combine the two shorter interpolants
with linear endpoint factors, then compare coefficients at the degree bound, even
if the actual degree is lower.

`dividedDifferenceTable` is a mathematical table indexed by start and order, with
one entry for every contiguous nonempty subtuple. The zeroth row consists of the
samples. Each cell of positive order uses two entries in the preceding row. In a
row-by-row evaluation those entries are stored and reused. For `n + 1` nodes there
are exactly `n * (n + 1) / 2` updates. With samples and endpoint spacings supplied,
each update counts one value subtraction and one division in the unit-cost exact
arithmetic model. Forming the spacings on demand adds one node subtraction per
update. This counts arithmetic operations, not bit complexity or the cost of
evaluating a Lean term of type `ℝ`.

## References

* D. Levy, *Introduction to Numerical Analysis*, 4 January 2021, §3.6, Lemma 3.7
  and its proof, printed pp. 28–29 (PDF pp. 32–33).
  <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
-/

public section

open Finset Polynomial
open scoped Polynomial

namespace Lagrange

private lemma degree_interpolate_univ_le {k : ℕ} (v : Fin (k + 1) → ℝ)
    (hv : Function.Injective v) (f : ℝ → ℝ) :
    (interpolate univ v (f ∘ v)).degree ≤ (k : WithBot ℕ) := by
  simpa using degree_interpolate_le (s := univ) (v := v) (f ∘ v) hv.injOn

private lemma dividedDifferences_last_eq_coeff_univ {k : ℕ} (v : Fin (k + 1) → ℝ)
    (hv : Function.Injective v) (f : ℝ → ℝ) :
    (dividedDifferences v hv f).val (Fin.last k) = (interpolate univ v (f ∘ v)).coeff k :=
  (dividedDifferences v hv f).property.1 (Fin.last k) _ (degree_interpolate_univ_le v hv f)
    (fun i _ => eval_interpolate_at_node (f ∘ v) hv.injOn (mem_univ i))

private lemma interpolate_univ_eq_endpoint_combination {m : ℕ} (x : Fin (m + 2) → ℝ)
    (hx : Function.Injective x) (f : ℝ → ℝ) :
    interpolate univ x (f ∘ x) =
      C ((x (Fin.last (m + 1)) - x 0)⁻¹) *
        ((X - C (x 0)) * interpolate univ (x ∘ Fin.succ) (f ∘ (x ∘ Fin.succ)) -
          (X - C (x (Fin.last (m + 1)))) *
            interpolate univ (x ∘ Fin.castSucc) (f ∘ (x ∘ Fin.castSucc))) := by
  let s : Fin (m + 1) → ℝ := x ∘ Fin.succ
  let p : Fin (m + 1) → ℝ := x ∘ Fin.castSucc
  let Pₛ := interpolate univ s (f ∘ s)
  let Pₚ := interpolate univ p (f ∘ p)
  let a := x 0
  let b := x (Fin.last (m + 1))
  have hs : Function.Injective s := hx.comp (Fin.succEmb (m + 1)).injective
  have hp : Function.Injective p :=
    hx.comp (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)).injective
  have hne : b - a ≠ 0 := sub_ne_zero.mpr fun h => by
    have hidx := congrArg Fin.val (hx h)
    simp only [Fin.val_last, Fin.val_zero] at hidx
    omega
  have hlinear (Q : ℝ[X]) (t : ℝ) (hQ : Q.degree ≤ (m : WithBot ℕ)) :
      ((X - C t) * Q).degree ≤ ((m + 1 : ℕ) : WithBot ℕ) := calc
    _ ≤ (1 : WithBot ℕ) + (m : WithBot ℕ) :=
      degree_mul_le_of_le (degree_X_sub_C t).le hQ
    _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_comm]
  have hsub : ((X - C a) * Pₛ - (X - C b) * Pₚ).degree ≤ ((m + 1 : ℕ) : WithBot ℕ) := by
    rw [sub_eq_add_neg]
    apply (degree_add_le _ _).trans
    apply max_le
    · exact hlinear Pₛ a (degree_interpolate_univ_le s hs f)
    · rw [degree_neg]
      exact hlinear Pₚ b (degree_interpolate_univ_le p hp f)
  have hdeg : (C ((b - a)⁻¹) * ((X - C a) * Pₛ - (X - C b) * Pₚ)).degree ≤
      ((m + 1 : ℕ) : WithBot ℕ) := by
    simpa only [zero_add] using
      (degree_mul_le_of_le (p := C ((b - a)⁻¹)) degree_C_le hsub)
  -- At a missing endpoint the corresponding factor vanishes.
  have hevalₛ (i : Fin (m + 2)) : (x i - a) * Pₛ.eval (x i) = (x i - a) * f (x i) := by
    refine Fin.cases ?_ ?_ i
    · simp [a]
    · intro j
      have hj : Pₛ.eval (x j.succ) = f (x j.succ) :=
        eval_interpolate_at_node (f ∘ s) hs.injOn (mem_univ j)
      rw [hj]
  have hevalₚ (i : Fin (m + 2)) : (x i - b) * Pₚ.eval (x i) = (x i - b) * f (x i) := by
    refine Fin.lastCases ?_ ?_ i
    · simp [b]
    · intro j
      have hj : Pₚ.eval (x j.castSucc) = f (x j.castSucc) :=
        eval_interpolate_at_node (f ∘ p) hp.injOn (mem_univ j)
      rw [hj]
  symm
  apply eq_interpolate_of_eval_eq (f ∘ x) hx.injOn
  · rw [card_univ, Fintype.card_fin, Nat.cast_withBot]
    exact hdeg.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self (m + 1)))
  · intro i _
    change (C ((b - a)⁻¹) * ((X - C a) * Pₛ - (X - C b) * Pₚ)).eval (x i) = f (x i)
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    have hweight : x i - a - (x i - b) = b - a := by ring
    rw [hevalₛ i, hevalₚ i, ← sub_mul, hweight, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **Recursion for divided differences.** For distinct real nodes $x_0,\dots,x_{m+1}$ and
any real function $f$, the divided difference on the whole tuple is
$\bigl(f[x_1,\dots,x_{m+1}] - f[x_0,\dots,x_m]\bigr)/(x_{m+1}-x_0)$.
The nodes need not be ordered. The recurrence and the endpoint interpolation proof
are from D. Levy, *Introduction to Numerical Analysis*, §3.6, Lemma 3.7. -/
lemma dividedDifferences_recurrence {m : ℕ} (x : Fin (m + 2) → ℝ)
    (hx : Function.Injective x) (f : ℝ → ℝ) :
    (dividedDifferences x hx f).val (Fin.last (m + 1)) =
      ((dividedDifferences (x ∘ Fin.succ) (hx.comp (Fin.succEmb (m + 1)).injective) f).val
          (Fin.last m) -
        (dividedDifferences (x ∘ Fin.castSucc)
          (hx.comp (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)).injective) f).val (Fin.last m)) /
        (x (Fin.last (m + 1)) - x 0) := by
  have hs : Function.Injective (x ∘ Fin.succ) := hx.comp (Fin.succEmb (m + 1)).injective
  have hp : Function.Injective (x ∘ Fin.castSucc) :=
    hx.comp (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)).injective
  have hzero (v : Fin (m + 1) → ℝ) (hv : Function.Injective v) :
      (interpolate univ v (f ∘ v)).coeff (m + 1) = 0 :=
    coeff_eq_zero_of_degree_lt ((degree_interpolate_univ_le v hv f).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)))
  rw [dividedDifferences_last_eq_coeff_univ x hx f,
    dividedDifferences_last_eq_coeff_univ (x ∘ Fin.succ) hs f,
    dividedDifferences_last_eq_coeff_univ (x ∘ Fin.castSucc) hp f,
    interpolate_univ_eq_endpoint_combination x hx f]
  simp only [coeff_C_mul, coeff_sub, coeff_X_sub_C_mul, hzero (x ∘ Fin.succ) hs,
    hzero (x ∘ Fin.castSucc) hp, mul_zero, sub_zero, div_eq_mul_inv]
  exact mul_comm _ _

private def windowIndex {n i k : ℕ} (h : i + k < n) (j : Fin (k + 1)) : Fin n :=
  ⟨i + j.val, by have := j.isLt; omega⟩

private lemma windowIndex_injective {n i k : ℕ} (h : i + k < n) :
    Function.Injective (windowIndex (i := i) (k := k) h) := by
  intro a b hab
  apply Fin.ext
  have heq : i + a.val = i + b.val := congrArg Fin.val hab
  omega

/-- The cell at start `i` and order `k` is the last divided difference of the nodes
at indices `i` through `i + k`, inclusive. The bound `i + k < n` restricts the table
to valid cells for `n` nodes. -/
noncomputable def dividedDifferenceTable {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (f : ℝ → ℝ) (i k : ℕ) (h : i + k < n) : ℝ :=
  (dividedDifferences (x ∘ windowIndex (i := i) (k := k) h)
    (hx.comp (windowIndex_injective (i := i) (k := k) h)) f).val (Fin.last k)

/-- The zeroth row of the divided-difference table is given by the sampled values. -/
lemma dividedDifferenceTable_zero {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (f : ℝ → ℝ) (i : ℕ) (hi : i < n) :
    dividedDifferenceTable x hx f i 0 hi = f (x ⟨i, hi⟩) := by
  unfold dividedDifferenceTable
  exact dividedDifferences_zero (x ∘ windowIndex (i := i) (k := 0) hi)
    (hx.comp (windowIndex_injective (i := i) (k := 0) hi)) f

private lemma dividedDifferences_last_congr {k : ℕ} {v w : Fin (k + 1) → ℝ}
    (h : v = w) (hv : Function.Injective v) (hw : Function.Injective w) (f : ℝ → ℝ) :
    (dividedDifferences v hv f).val (Fin.last k) =
      (dividedDifferences w hw f).val (Fin.last k) := by
  subst w
  rfl

/-- A valid cell of order `k + 1` uses the difference of the two adjacent cells in
row `k`, divided by its endpoint spacing. The spacing is nonzero by injectivity. -/
lemma dividedDifferenceTable_succ {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (f : ℝ → ℝ) (i k : ℕ) (h : i + (k + 1) < n) :
    dividedDifferenceTable x hx f i (k + 1) h =
      (dividedDifferenceTable x hx f (i + 1) k (by omega) -
        dividedDifferenceTable x hx f i k (by omega)) /
        (x ⟨i + (k + 1), h⟩ - x ⟨i, by omega⟩) := by
  let v : Fin (k + 2) → ℝ := x ∘ windowIndex (i := i) (k := k + 1) h
  have hv : Function.Injective v := hx.comp (windowIndex_injective (i := i) (k := k + 1) h)
  have hsuffix : v ∘ (Fin.succ : Fin (k + 1) → Fin (k + 2)) =
      x ∘ windowIndex (i := i + 1) (k := k) (by omega) := by
    funext j
    apply congrArg x
    apply Fin.ext
    change i + (j.val + 1) = (i + 1) + j.val
    omega
  have hs : (dividedDifferences (v ∘ Fin.succ) (hv.comp (Fin.succEmb (k + 1)).injective) f).val
      (Fin.last k) = dividedDifferenceTable x hx f (i + 1) k (by omega) := by
    unfold dividedDifferenceTable
    exact dividedDifferences_last_congr hsuffix (hv.comp (Fin.succEmb (k + 1)).injective)
      (hx.comp (windowIndex_injective (i := i + 1) (k := k) (by omega))) f
  change (dividedDifferences v hv f).val (Fin.last (k + 1)) = _
  rw [dividedDifferences_recurrence v hv f, hs]
  rfl

/-- For `n + 1` nodes, row `k + 1` is scheduled when `k < n`. Its starts run through
`range (n - k)`, so the schedule visits exactly the valid positive-order cells. -/
lemma dividedDifferenceTable_update_mem {n i k : ℕ} :
    k ∈ range n ∧ i ∈ range (n - k) ↔ i + (k + 1) < n + 1 := by
  simp only [mem_range]
  omega

/-- The exact number of positive-order updates for `n + 1` nodes, obtained by
summing the cardinality of each scheduled row. With endpoint spacings available,
this is both the number of value subtractions and the number of divisions. -/
lemma dividedDifferenceTable_update_count (n : ℕ) :
    (∑ k ∈ range n, (range (n - k)).card) = n * (n + 1) / 2 := by
  simp only [card_range]
  have hsum (r : ℕ) : 2 * (∑ k ∈ range r, (r - k)) = r * (r + 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [mul_add, ih]
      ring
  have h := hsum n
  omega

end Lagrange
