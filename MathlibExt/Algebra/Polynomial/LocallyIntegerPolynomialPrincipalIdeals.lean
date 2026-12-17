/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Span
public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Int.Interval

/-!
# Principal ideals of locally integer polynomial functions

On any infinite set of integers, stabilizing products of integer polynomials give a strictly
increasing sequence of principal ideals in the ring of locally integer polynomial functions.
We use symmetric integer intervals in Borisov's construction and square the vanishing factors
before adding one, so every polynomial in the product takes positive integer values.

## References

* Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025), Article A41,
  pp. 1–16, Theorem 4 and Lemma 4 (the domain property).
-/

open Polynomial

namespace MetaMathlibExt

private noncomputable def intervalFactor (n : ℕ) : ℤ[X] :=
  1 + (∏ a ∈ Finset.Icc (-(n : ℤ)) n, (X - C a)) ^ 2

private theorem eval_intervalFactor (n : ℕ) (x : ℤ) :
    (intervalFactor n).eval x = 1 + (∏ a ∈ Finset.Icc (-(n : ℤ)) n, (x - a)) ^ 2 := by
  simp only [intervalFactor, eval_add, eval_one, eval_pow, eval_prod, eval_sub, eval_X, eval_C]

private theorem eval_intervalFactor_eq_one (n : ℕ) {x : ℤ} (hx : x.natAbs ≤ n) :
    (intervalFactor n).eval x = 1 := by
  have hx' : x ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.mpr (by omega)
  rw [eval_intervalFactor, Finset.prod_eq_zero hx' (sub_self x),
    zero_pow (by decide : 2 ≠ 0), add_zero]

private theorem one_lt_eval_intervalFactor (n : ℕ) {x : ℤ}
    (hx : x ∉ Set.Icc (-(n : ℤ)) n) : 1 < (intervalFactor n).eval x := by
  rw [eval_intervalFactor]
  apply lt_add_of_pos_right
  apply sq_pos_of_ne_zero
  refine Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr ?_
  rintro rfl
  exact hx (Finset.mem_Icc.mp ha)

/- The value of the tail product after omitting the factors that already evaluate to one. -/
private noncomputable def tailProduct (n : ℕ) (x : ℤ) : ℤ :=
  ∏ j ∈ Finset.Ico n x.natAbs, (intervalFactor j).eval x

private theorem eval_truncatedProduct (n k : ℕ) {x : ℤ} (hx : x.natAbs ≤ k) :
    (∏ j ∈ Finset.Ico n k, intervalFactor j).eval x = tailProduct n x := by
  rw [eval_prod, tailProduct]
  symm
  refine Finset.prod_subset (Finset.Ico_subset_Ico_right hx) fun j hj hj' => ?_
  apply eval_intervalFactor_eq_one
  exact le_of_not_gt fun h => hj' (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, h⟩)

private noncomputable def tailLIP (U : Set ℤ) (n : ℕ) : lipSubring U := by
  refine ⟨fun x => tailProduct n x, mem_lipSubring_iff.mpr ?_⟩
  intro S
  let radius (x : U) := (x : ℤ).natAbs
  -- One truncation works for every point of the finite test set.
  refine ⟨∏ j ∈ Finset.Ico n (S.sup radius), intervalFactor j, ?_⟩
  intro x hx
  exact eval_truncatedProduct n (S.sup radius) (Finset.le_sup (f := radius) hx)

private theorem tailLIP_succ_mul (U : Set ℤ) (n : ℕ) :
    tailLIP U (n + 1) * polynomialToLIP U (intervalFactor n) = tailLIP U n := by
  apply Subtype.ext
  funext x
  change tailProduct (n + 1) x * (polynomialToLIP U (intervalFactor n) : U → ℤ) x = tailProduct n x
  let k := max (n + 1) (x : ℤ).natAbs
  have hk : (x : ℤ).natAbs ≤ k := le_max_right _ _
  rw [polynomialToLIP_apply, ← eval_truncatedProduct (n + 1) k hk, ← eval_truncatedProduct n k hk,
    ← eval_mul, mul_comm,
    ← Finset.prod_eq_prod_Ico_succ_bot (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _))]

/-- **Infinite ascending chains of principal ideals in LIP rings.** Let $U \subseteq \mathbb{Z}$ be
infinite, and write $\mathrm{LIP}(U)$ for the ring of locally integer polynomial functions on $U$:
the functions $U \to \mathbb{Z}$ whose restriction to every finite subset of $U$ agrees with a
polynomial with integer coefficients. Then there are $g_0, g_1, g_2, \ldots \in \mathrm{LIP}(U)$
such that the principal ideals of $\mathrm{LIP}(U)$ they generate form a strictly increasing chain
$(g_0) \subsetneq (g_1) \subsetneq (g_2) \subsetneq \cdots$.

In particular $\mathrm{LIP}(U)$ is not Noetherian.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Theorem 4 (`integers-2025-A41-thm-4`). -/
public theorem exists_strictMono_principal_ideals {U : Set ℤ} (hU : U.Infinite) :
    ∃ g : ℕ → lipSubring U, StrictMono fun n => Ideal.span ({g n} : Set (lipSubring U)) := by
  have := lipSubring_isDomain hU
  refine ⟨tailLIP U, strictMono_nat_of_lt_succ fun n => ?_⟩
  rw [← tailLIP_succ_mul U n]
  obtain ⟨z, hz, hout⟩ := hU.exists_notMem_finite (Set.finite_Icc (-(n : ℤ)) n)
  let x : U := ⟨z, hz⟩
  apply Ideal.factors_decreasing
  · intro hzero
    have hval : tailProduct (n + 1) z = 0 := congrArg (fun f : lipSubring U => f.val x) hzero
    apply (Finset.prod_ne_zero_iff.mpr fun j _ => ?_) hval
    rw [eval_intervalFactor]
    exact (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
  · intro hunit
    have heval := hunit.map ((Pi.evalRingHom (fun _ : U => ℤ) x).comp (lipSubring U).subtype)
    change IsUnit ((polynomialToLIP U (intervalFactor n) : U → ℤ) x) at heval
    rw [polynomialToLIP_apply] at heval
    exact (not_le_of_gt (one_lt_eval_intervalFactor n hout))
      (Int.le_of_dvd zero_lt_one (isUnit_iff_dvd_one.mp heval))

end MetaMathlibExt
