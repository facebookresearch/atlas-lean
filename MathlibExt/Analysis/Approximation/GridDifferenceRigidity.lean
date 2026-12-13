/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Recognizing polynomials by differences on refining grids -/

public section

open Set Finset Function Polynomial

namespace Real

private lemma polynomial_on_nat {u : ℕ → ℝ} {d : ℕ} (h : (fwdDiff 1)^[d + 1] u = 0) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ k : ℕ, P.eval (k : ℝ) = u k := by
  let a (j : ℕ) := (fwdDiff 1)^[j] u 0
  have ha {j : ℕ} (hj : d < j) : a j = 0 := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show d + 1 ≤ j from hj)
    dsimp only [a]; rw [show j = v + (d + 1) by omega, iterate_add_apply, h]
    simp [fwdDiff_iter_eq_sum_shift]
  let P := ∑ j ∈ range (d+1), C (a j / j.factorial) * descPochhammer ℝ j
  refine ⟨P, natDegree_sum_le_of_forall_le _ _ (fun j hj =>
    (natDegree_C_mul_le _ _).trans (by rw [descPochhammer_natDegree]; simpa using hj)), ?_⟩
  intro k
  let A (j : ℕ) := (k.choose j : ℝ) * a j
  have hv : P.eval (k : ℝ) = ∑ j ∈ range (d+1), A j := by
    dsimp only [P]; rw [eval_finsetSum]; apply sum_congr rfl; intro j _
    rw [eval_mul, eval_C]; dsimp only [A]; rw [Nat.cast_choose_eq_descPochhammer_div]; ring
  have hn := shift_eq_sum_fwdDiff_iter (1 : ℕ) u k 0
  simp only [zero_add, nsmul_eq_mul, Nat.cast_id, mul_one] at hn
  rw [hv, hn]; change (∑ j ∈ range (d+1), A j) = ∑ j ∈ range (k+1), A j
  rcases le_total d k with hd | hk
  · apply sum_subset (range_mono (by omega)); intro j _ hj
    simp only [Finset.mem_range] at hj; simp [A, ha (by omega : d < j)]
  · symm; apply sum_subset (range_mono (by omega)); intro j _ hj
    simp only [Finset.mem_range] at hj; simp [A, Nat.choose_eq_zero_of_lt (by omega : k < j)]

private lemma grid_poly {q : ℕ} (hq : 0 < q) {f : ℝ → ℝ} {d : ℕ}
    (h : (fwdDiff 1)^[d + 1] (fun k : ℕ => f ((k : ℝ) / q)) = 0) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ k : ℕ, P.eval (k / (q : ℝ)) = f (k / (q : ℝ)) := by
  obtain ⟨R, hr, he⟩ := polynomial_on_nat h
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨R.comp (C (q : ℝ) * X), ?_, fun k => ?_⟩
  · rw [natDegree_comp, natDegree_C_mul hn, natDegree_X, mul_one]; exact hr
  · rw [eval_comp, eval_mul, eval_C, eval_X, mul_comm (q : ℝ), div_mul_cancel₀ _ hn]
    exact he k

private lemma grid_dense {D : Set ℕ} (hD : ¬ BddAbove D) :
    Ici (0 : ℝ) ⊆ closure {x : ℝ | ∃ q ∈ D, ∃ k : ℕ, x = k / (q : ℝ)} := by
  intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  obtain ⟨q, hqD, hq⟩ := not_bddAbove_iff.mp hD N
  have hq' : 1 / ε < (q : ℝ) := hN.trans (by exact_mod_cast hq)
  have hp : 0 < (q : ℝ) := (by positivity : 0 < 1 / ε).trans hq'
  let k := ⌊x*q⌋₊
  have h₁ : (k : ℝ) ≤ x*q := Nat.floor_le (mul_nonneg hx hp.le)
  have h₂ : x*q < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨k / (q : ℝ), ⟨q, hqD, k, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr h₁)), sub_lt_iff_lt_add]
  apply (mul_lt_mul_iff_left₀ hp).mp
  rw [add_mul, div_mul_cancel₀ _ hp.ne']; linarith [(div_lt_iff₀ hε).mp hq']

/-- **Polynomial recognition by forward differences on reciprocal-integer grids.** Let $D$ be an
unbounded set of positive integer denominators, $d\ge0$ an integer, and $f$ continuous on
$[0,\infty)$. There is a real polynomial of degree at most $d$ agreeing with $f$ on that
half-line if and only if for every $q\in D$ the sequence $u_k=f(k/q)$, $k\ge0$, has identically
zero forward difference of order $d+1$, where $(\Delta u)_k=u_{k+1}-u_k$.

Source: proved here. -/
theorem exists_polynomial_iff_grid_differences {D : Set ℕ} (hpos : ∀ q ∈ D, 0 < q)
    (hD : ¬ BddAbove D) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (d : ℕ) :
    (∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ x ∈ Ici (0 : ℝ), P.eval x = f x) ↔
      ∀ q ∈ D, (fwdDiff 1)^[d + 1] (fun k : ℕ => f ((k : ℝ) / q)) = 0 := by
  constructor
  · rintro ⟨P, hp, he⟩ q hq
    let R := P.comp (C (q : ℝ)⁻¹ * X)
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (hpos q hq).ne'
    have hr : R.natDegree ≤ d := by
      dsimp only [R]; rw [natDegree_comp, natDegree_C_mul (inv_ne_zero hq'), natDegree_X, mul_one]
      exact hp
    have hs (k : ℕ) : R.eval (k : ℝ) = f (k / (q : ℝ)) := by
      simpa [R, eval_comp, div_eq_inv_mul] using
        he (k / (q : ℝ)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    funext k
    have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
      (Nat.lt_succ_of_le hr)) (k : ℝ)
    rw [fwdDiff_iter_eq_sum_shift] at hz ⊢
    have hval (j : ℕ) : R.eval ((k : ℝ) + (j : ℝ)) = f (((k : ℝ) + j) / q) := by
      simpa only [Nat.cast_add] using hs (k + j)
    simpa [nsmul_eq_mul, hval] using hz
  · intro h
    have ex q (hq : q ∈ D) := grid_poly (hpos q hq) (h q hq)
    obtain ⟨q₀, hq₀, _⟩ := not_bddAbove_iff.mp hD 0
    obtain ⟨P, hp, hP⟩ := ex q₀ hq₀
    have anchors (R : ℝ[X]) (q : ℕ) (hq : q ∈ D)
        (hr : ∀ k : ℕ, R.eval (k / (q : ℝ)) = f (k / (q : ℝ))) (k : ℕ) : R.eval (k : ℝ) = f k := by
      simpa [Nat.cast_mul, (show (q : ℝ) ≠ 0 by exact_mod_cast (hpos q hq).ne')] using hr (k*q)
    let S := {x : ℝ | ∃ q ∈ D, ∃ k : ℕ, x = k / (q : ℝ)}
    have hs : EqOn (fun x => P.eval x) f S := by
      rintro x ⟨q, hq, k, rfl⟩; obtain ⟨R, _, hr⟩ := ex q hq
      have hPR : P = R := by
        apply P.eq_of_infinite_eval_eq R
        apply (infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
        rintro _ ⟨i, rfl⟩; exact (anchors P q₀ hq₀ hP i).trans (anchors R q hq hr i).symm
      rw [hPR]; exact hr k
    refine ⟨P, hp, fun x hx => ?_⟩
    apply hs.of_subset_closure P.continuous.continuousOn hf ?_ (grid_dense hD) hx
    rintro _ ⟨q, _, k, rfl⟩; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **A nonpolynomial function invisible on grids with bounded denominators.** For any bounded
set $D$ of positive integers, there is a continuous real function $f$ vanishing at every
$k/q$ with $q\in D$ and $k\ge 0$ an integer, but agreeing with no polynomial on $[0,\infty)$.

Source: proved here. -/
theorem exists_nonpolynomial_zero_on_bounded_grids {D : Set ℕ} (hpos : ∀ q ∈ D, 0 < q)
    (hD : BddAbove D) : ∃ f : ℝ → ℝ, Continuous f ∧ (∀ q ∈ D, ∀ k : ℕ, f (k / (q : ℝ)) = 0) ∧
      ¬ ∃ P : ℝ[X], ∀ x ∈ Ici (0 : ℝ), P.eval x = f x := by
  obtain ⟨N, hN⟩ := hD
  let b : ℝ := 1 / ((N : ℝ) + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  let f (x : ℝ) := max 0 (min x (b - x))
  have hz (x : ℝ) (hx : b ≤ x) : f x = 0 :=
    max_eq_left ((min_le_right x (b - x)).trans (sub_nonpos.mpr hx))
  refine ⟨f, by dsimp [f]; fun_prop, ?_, ?_⟩
  · intro q hq k; cases k with
    | zero => simp [f, hb.le]
    | succ k =>
      apply hz
      have hq' : 0 < (q : ℝ) := by exact_mod_cast hpos q hq
      calc
        b ≤ 1 / (q : ℝ) := by
          apply one_div_le_one_div_of_le hq'; exact (by exact_mod_cast hN hq : (q : ℝ) ≤ N).trans
            (by linarith)
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos k) hq'.le
  · rintro ⟨P, he⟩
    have hp : P = 0 := P.eq_zero_of_infinite_isRoot ((Ioi_infinite b).mono fun x hx =>
      (he x (hb.trans (show b < x from hx)).le).trans (hz x (show b < x from hx).le))
    have hmid := he (b / 2) (by change 0 ≤ b / 2; positivity)
    have hval : f (b / 2) = b / 2 := by
      dsimp [f]; rw [show b - b / 2 = b / 2 by ring, min_self, max_eq_right (by positivity)]
    rw [hp, eval_zero, hval] at hmid; linarith

end Real
