/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Simultaneously diagonalized matrices as polynomials

Let `S = V diag(λ) V⁻¹` and `B = V diag(β) V⁻¹` be real matrices diagonalized by the same invertible
`V`, with `β i = β j` whenever `λ i = λ j`. If `S` has at most `L` distinct eigenvalues, then `B` is a
polynomial in `S` of degree less than `L` (Lagrange interpolation of `β` on the eigenvalues).

## Main declarations

* `Matrix.exists_eq_sum_smul_pow_of_diagonal_conj`
-/

@[expose] public section

open scoped BigOperators
open Polynomial

namespace Matrix

/-- If `S = V diag(λ) V⁻¹` and `B = V diag(β) V⁻¹` with `β` constant on the fibres of `λ`, and `λ`
takes at most `L` values, then `B = ∑_{k < L} c k • S ^ k` for some coefficients `c`. -/
theorem exists_eq_sum_smul_pow_of_diagonal_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S B V : Matrix ι ι ℝ) (lam : ι → ℝ) (L : ℕ)
    (hV : IsUnit V.det)
    (hS : S = V * Matrix.diagonal lam * V⁻¹)
    (hB : ∃ beta : ι → ℝ,
      B = V * Matrix.diagonal beta * V⁻¹ ∧
      ∀ i j, lam i = lam j → beta i = beta j)
    (hL : (Finset.image lam Finset.univ).card ≤ L) :
    ∃ c : Fin L → ℝ,
      B = ∑ k : Fin L, c k • S ^ k.val := by
  obtain ⟨beta, hBdiag, hcompat⟩ := hB
  have hinterp : ∃ c : Fin L → ℝ, ∀ i, ∑ k : Fin L, c k * lam i ^ k.val = beta i := by
    classical
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨fun _ => 0, fun i => isEmptyElim i⟩
    | inr h =>
      let s : Finset ℝ := Finset.image lam Finset.univ
      let p : ℝ[X] := Lagrange.interpolate s id
        (fun x => if hx : x ∈ s then beta (Classical.choose (Finset.mem_image.mp hx)) else 0)
      have hid : Set.InjOn (id : ℝ → ℝ) (↑s : Set ℝ) := fun _ _ _ _ hxy => hxy
      have hp_eval : ∀ i : ι, p.eval (lam i) = beta i := by
        intro i
        have hi : lam i ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        change Polynomial.eval (lam i) (Lagrange.interpolate s id
          (fun x => if hx : x ∈ s then beta (Classical.choose (Finset.mem_image.mp hx)) else 0)) = beta i
        have he := Lagrange.eval_interpolate_at_node
          (s := s) (v := (id : ℝ → ℝ))
          (r := fun x => if hx : x ∈ s then beta (Classical.choose (Finset.mem_image.mp hx)) else 0)
          hid hi
        change Polynomial.eval (id (lam i)) (Lagrange.interpolate s id
          (fun x => if hx : x ∈ s then beta (Classical.choose (Finset.mem_image.mp hx)) else 0)) = beta i
        rw [he]
        simp only [hi, ↓reduceDIte]
        exact hcompat (Classical.choose (Finset.mem_image.mp hi)) i
          (Classical.choose_spec (Finset.mem_image.mp hi)).2
      have hs_nonempty : s.Nonempty := ⟨lam (Classical.choice h),
        Finset.mem_image.mpr ⟨Classical.choice h, Finset.mem_univ _, rfl⟩⟩
      have hLpos : 0 < L := lt_of_lt_of_le (Finset.card_pos.mpr hs_nonempty) hL
      have hp_natDegree : p.natDegree < L := by
        by_cases hp : p = 0
        · rw [hp, Polynomial.natDegree_zero]
          exact hLpos
        · exact (Polynomial.natDegree_lt_iff_degree_lt hp).2
            ((Lagrange.degree_interpolate_lt _ hid).trans_le (by exact_mod_cast hL))
      refine ⟨fun k => p.coeff k.val, ?_⟩
      intro i
      rw [← hp_eval i, Polynomial.eval_eq_sum_range' hp_natDegree]
      rw [← Fin.sum_univ_eq_sum_range]
  obtain ⟨c, hc⟩ := hinterp
  refine ⟨c, ?_⟩
  have hpow : ∀ n : ℕ, S ^ n = V * Matrix.diagonal (fun i => lam i ^ n) * V⁻¹ := by
    intro n
    induction n with
    | zero =>
        rw [pow_zero]
        simp only [pow_zero, Matrix.diagonal_one]
        rw [Matrix.mul_one]
        exact (Matrix.mul_nonsing_inv V hV).symm
    | succ n ih =>
        rw [pow_succ, ih, hS]
        calc
          (V * Matrix.diagonal (fun i => lam i ^ n) * V⁻¹) *
              (V * Matrix.diagonal lam * V⁻¹) =
              V * Matrix.diagonal (fun i => lam i ^ n) *
                (V⁻¹ * V) * Matrix.diagonal lam * V⁻¹ := by
                  simp only [Matrix.mul_assoc]
          _ = V * Matrix.diagonal (fun i => lam i ^ n) *
                Matrix.diagonal lam * V⁻¹ := by rw [Matrix.nonsing_inv_mul V hV, Matrix.mul_one]
          _ = V * Matrix.diagonal (fun i => lam i ^ (n + 1)) * V⁻¹ := by
                rw [Matrix.mul_assoc V, Matrix.diagonal_mul_diagonal]
                simp only [pow_succ]
  rw [hBdiag]
  calc
    V * Matrix.diagonal beta * V⁻¹ =
        V * Matrix.diagonal (fun i => ∑ k : Fin L,
          c k * lam i ^ k.val) * V⁻¹ := by
            congr 2
            exact congrArg Matrix.diagonal (funext fun i => (hc i).symm)
    _ = V * (∑ k : Fin L, c k • Matrix.diagonal
          (fun i => lam i ^ k.val)) * V⁻¹ := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst j
              simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
                mul_zero, Finset.sum_const_zero]
    _ = ∑ k : Fin L, c k • (V * Matrix.diagonal
          (fun i => lam i ^ k.val) * V⁻¹) := by
            simp only [Matrix.mul_sum, Matrix.sum_mul,
              Matrix.mul_smul, Matrix.smul_mul]
    _ = ∑ k : Fin L, c k • S ^ k.val := by
            congr 1
            funext k
            rw [hpow]

end Matrix
