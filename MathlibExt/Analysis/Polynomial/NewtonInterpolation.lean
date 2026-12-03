/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Polynomial.DividedDifferences

/-!
# Newton form of the interpolating polynomial

For an injective tuple of `n + 1` real nodes and any real function, each prefix Lagrange
interpolant is the sum of the Newton basis polynomials weighted by the divided differences.
We use the existing full-tuple evaluation formula on each restricted tuple, then compare
coefficients via the defining property of the divided differences. The one-step formula
follows by separating the last summand.

## References

* Doron Levy, *Introduction to Numerical Analysis*, University of Maryland, January 4, 2021,
  Theorem 3.1, equation (3.3), and §3.6, equation (3.24).
  <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
-/

open Finset Lagrange Polynomial
open scoped Polynomial

namespace MathlibExt.Analysis.Polynomial

variable {n : ℕ} {x : Fin (n + 1) → ℝ}

private theorem degree_interpolate_prefix_le (hx : Function.Injective x) (f : ℝ → ℝ)
    (j : Fin (n + 1)) : (interpolate (Iic j) x (f ∘ x)).degree ≤ (j.val : WithBot ℕ) := by
  simpa only [Fin.card_Iic, Nat.add_sub_cancel, Nat.cast_withBot] using
    degree_interpolate_le (s := Iic j) (f ∘ x) hx.injOn

-- Apply the full-tuple evaluation formula after restricting to the desired prefix.
private theorem interpolate_prefix_eq_sum_dividedDifferences (hx : Function.Injective x)
    (f : ℝ → ℝ) (j : Fin (n + 1)) :
    interpolate (Iic j) x (f ∘ x) =
      ∑ k ∈ Iic j, C ((dividedDifferences x hx f).val k) * nodal (Iio k) x := by
  let h : j.val + 1 ≤ n + 1 := j.isLt
  let e := Fin.castLEEmb h
  let y := x ∘ e
  have hy : Function.Injective y := hx.comp e.injective
  have hnodes : (univ : Finset (Fin (j.val + 1))).map e = Iic j := by
    have he : e (⊤ : Fin (j.val + 1)) = j := Fin.ext rfl
    rw [← Iic_top, show e = Fin.castLEEmb h from rfl, Fin.map_castLEEmb_Iic]
    exact congrArg Iic he
  have hpoly : interpolate (Iic j) x (f ∘ x) = interpolate univ y (f ∘ y) := by
    refine eq_interpolate_of_eval_eq _ hy.injOn ?_ (fun i _ ↦ ?_)
    · rw [card_univ, Fintype.card_fin, Nat.cast_withBot]
      exact (degree_interpolate_prefix_le hx f j).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
    · have hi : e i ≤ j := Nat.le_of_lt_succ i.isLt
      exact eval_interpolate_at_node _ hx.injOn (mem_Iic.mpr hi)
  have hcoeff (k : Fin (j.val + 1)) :
      (dividedDifferences y hy f).val k = (dividedDifferences x hx f).val (e k) := by
    let Q := interpolate (Iic (e k)) x (f ∘ x)
    have hdeg := degree_interpolate_prefix_le hx f (e k)
    have heval (i : Fin (n + 1)) (hi : i ≤ e k) : Q.eval (x i) = f (x i) :=
      eval_interpolate_at_node _ hx.injOn (mem_Iic.mpr hi)
    exact ((dividedDifferences y hy f).property.1 k Q hdeg
      (fun i hi ↦ heval (e i) hi)).trans
      (((dividedDifferences x hx f).property.1 (e k) Q hdeg heval).symm)
  apply Polynomial.funext
  intro t
  rw [hpoly]
  change (interpolate univ y (fun k ↦ f (y k))).eval t = _
  rw [eval_interpolate_univ_eq_evalInterpolant, (dividedDifferences y hy f).property.2 t]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_nodal, ← hnodes, sum_map]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hcoeff k]
  congr 1
  calc
    _ = ∏ i ∈ (Iio k).map e, (t - x i) := (prod_map _ _ _).symm
    _ = _ := by rw [show (Iio k).map e = Iio (e k) from Fin.map_castLEEmb_Iio k h]

/-- **Newton form of the interpolating polynomial.** Let `x : Fin (n + 1) → ℝ` be injective
and `f : ℝ → ℝ` arbitrary. The nodes need not be ordered by value. Write `Q j` for the
Lagrange interpolant on the prefix ending at `j`. It has degree at most `j`, takes the
value `f (x i)` at each `i ≤ j`, and is the only polynomial with these properties.
It equals the sum over `k ≤ j` of the divided difference at `k` times the nodal polynomial
`∏ i < k, (X - C (x i))`. The empty product for `k = 0` is `1`. For each `j : Fin n`, the
prefix ending at `j.succ` extends the one ending at `j.castSucc` by just the summand
at `j.succ`. Thus for `n = 0` the formula gives one constant and no extension step.
The degree bound uses `Polynomial.degree`, with degree `⊥` for the zero polynomial.

See Doron Levy, *Introduction to Numerical Analysis*, Theorem 3.1, (3.3), and §3.6, (3.24). -/
public theorem interpolate_prefix_eq_newton (x : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) (f : ℝ → ℝ) :
    let Q := fun j ↦ interpolate (Iic j) x (f ∘ x)
    let a := (dividedDifferences x hx f).val
    (∀ j : Fin (n + 1),
      Q j = (∑ k ∈ Iic j, C (a k) * nodal (Iio k) x) ∧
      (Q j).degree ≤ (j.val : WithBot ℕ) ∧
      (∀ i ≤ j, (Q j).eval (x i) = f (x i)) ∧
      (∀ p : ℝ[X], p.degree ≤ (j.val : WithBot ℕ) →
        (∀ i ≤ j, p.eval (x i) = f (x i)) → p = Q j)) ∧
    (∀ j : Fin n, Q j.succ = Q j.castSucc + C (a j.succ) * nodal (Iio j.succ) x) := by
  dsimp only
  have hsum := interpolate_prefix_eq_sum_dividedDifferences hx f
  refine ⟨fun j ↦ ⟨hsum j, degree_interpolate_prefix_le hx f j,
    fun i hi ↦ eval_interpolate_at_node _ hx.injOn (mem_Iic.mpr hi), ?_⟩, ?_⟩
  · intro p hp heval
    refine eq_interpolate_of_eval_eq _ hx.injOn ?_ (fun i hi ↦ heval i (mem_Iic.mp hi))
    rw [Fin.card_Iic, Nat.cast_withBot]
    exact hp.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  · intro j
    have hI : Iio j.succ = Iic j.castSucc := by
      ext i
      simp only [mem_Iio, mem_Iic, Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    rw [hsum j.succ, hsum j.castSucc, ← insert_Iio, sum_insert notMem_Iio_self, hI, add_comm]

end MathlibExt.Analysis.Polynomial
