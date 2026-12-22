/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# First hits and one-step killing deficits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks, self-loops and hitting, pp. 35–37. Vadhan discusses finite walks and
hitting. The rowwise calibration and zero-deficit ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.HitTableKillingDeficitCalibration
open Finset Matrix

/-- **First-hit compatibility with proposed diagonal visit scales.** For a finite
killed walk, the visit matrix is the hit table $H$ with column $j$ multiplied by the
expected visits from $j$ itself. Compatibility asks that this be a right inverse of $1-P$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks, self-loops and hitting, pp. 35–37. Vadhan studies hitting in finite walks.
This first-hit and visit-scale compatibility equation is defined here. -/
def fits {I : Type*} [Fintype I] [DecidableEq I] (P H : Matrix I I ℝ) (d : I → ℝ) :=
  (1-P)*(H*diagonal d)=1

/-- **One-step killing deficits remove the first-hit row-scale ambiguity.** On a
finite state set let all diagonal visit scales be positive and suppose the visit equation
holds. Each inverse-hit row sum is its visit scale times its one-step killing chance.
Two compatible tables with the same positive deficit at a site have identical rows there.
At a zero deficit, slowing only that row by a positive factor at most one and increasing
its visit scale inversely preserves the equation, nonnegativity and every deficit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks, self-loops and hitting, pp. 35–37. Vadhan treats loops and hitting. The row
calibration from killing deficits and the explicit preserved family are proved here. -/
theorem calibrate {I : Type*} [Fintype I] [DecidableEq I] (H P : Matrix I I ℝ) (d : I → ℝ)
    (pos : ∀ i, 0 < d i) (valid : fits P H d) :
    let loss := fun (A : Matrix I I ℝ) i ↦ 1-∑ j,A i j
    H⁻¹=diagonal d*(1-P) ∧ (∀ i,(∑ j,H⁻¹ i j)=d i*loss P i) ∧
      (∀ Q e,(∀ i,0 < e i) → fits Q H e → ∀ i,loss Q i=loss P i → loss P i≠0 →
        e i=d i ∧ ∀ j,Q i j=P i j) ∧
      ∀ z t,loss P z=0 → t∈Set.Ioc (0:ℝ) 1 →
        let c := fun i ↦ if i=z then t else 1
        let Q := 1-diagonal c*(1-P)
        fits Q H (fun i ↦ d i/c i) ∧ loss Q=loss P ∧
          ((∀ i j,0 ≤ P i j) → ∀ i j,0 ≤ Q i j) := by
  classical
  intro loss
  have inv (Q : Matrix I I ℝ) e (ep : ∀ i,0 < e i) (ok : fits Q H e) : H⁻¹=diagonal e*(1-Q) := by
    apply inv_eq_left_inv; rw [mul_assoc]; ext i j
    have h := congrFun (congrFun ok i) j
    change ((1-Q)*(H*diagonal e)) i j=_ at h; rw [← mul_assoc,mul_diagonal] at h
    rw [diagonal_mul]; by_cases eq : i=j
    · subst j; rw [mul_comm]; exact h
    · rw [one_apply_ne eq] at h ⊢; rw [(mul_eq_zero.mp h).resolve_right (ep j).ne',mul_zero]
  have sums (Q : Matrix I I ℝ) (e : I → ℝ) (i : I) : (∑ j,(diagonal e*(1-Q)) i j)=e i*loss Q i := by
    simp only [diagonal_mul,Matrix.sub_apply,← mul_sum,sum_sub_distrib,
      Matrix.one_apply,sum_ite_eq,mem_univ,ite_true,loss]
  have A := inv P d pos valid
  refine ⟨A,fun i ↦ A ▸ sums P d i,?_,?_⟩
  · intro Q e ep ok i eq ne; have B := inv Q e ep ok; have E := B.symm.trans A
    have row := congrArg (fun M : Matrix I I ℝ ↦ ∑ j,M i j) E
    change (∑ j,(diagonal e*(1-Q)) i j)=(∑ j,(diagonal d*(1-P)) i j) at row
    rw [sums,sums,eq] at row
    have ed := mul_right_cancel₀ ne row; refine ⟨ed,?_⟩; intro j
    have h := congrFun (congrFun E i) j; simp only [diagonal_mul,Matrix.sub_apply,ed] at h
    linarith only [mul_left_cancel₀ (pos i).ne' h]
  · intro z t zero range c Q
    have cp i : 0 < c i := by dsimp only [c]; split_ifs <;> first | exact range.1 | norm_num
    have eq : 1-Q=diagonal c*(1-P) := by dsimp [Q]; abel
    refine ⟨?_,?_,?_⟩
    · unfold fits; rw [eq,← Matrix.mul_assoc _ H (diagonal _),Matrix.mul_assoc (diagonal c) (1-P) H]
      ext i j; rw [mul_diagonal,diagonal_mul]; have h := congrFun (congrFun valid i) j
      change ((1-P)*(H*diagonal d)) i j=_ at h; rw [← mul_assoc,mul_diagonal] at h
      by_cases ij : i=j
      · subst j; field_simp [(cp i).ne']; linear_combination h
      · rw [one_apply_ne ij] at h ⊢; simp [(mul_eq_zero.mp h).resolve_right (pos j).ne']
    · funext i; have h := sums P c i; rw [← eq] at h
      simp only [Matrix.sub_apply,sum_sub_distrib,Matrix.one_apply,sum_ite_eq,
        mem_univ,ite_true] at h
      change 1-∑ j,Q i j=_; rw [h]; by_cases iz : i=z <;> simp [c,iz,zero]
    · intro non i j; change 0 ≤ ((1 : Matrix I I ℝ)-diagonal c*(1-P)) i j
      simp only [Matrix.sub_apply,diagonal_mul]
      have up : c i ≤ 1 := by dsimp [c]; split_ifs <;> simp [range.2]
      by_cases ij : i=j
      · subst j; rw [one_apply_eq]; nlinarith only [up,mul_nonneg (cp i).le (non i i)]
      · rw [one_apply_ne ij]; nlinarith only [mul_nonneg (cp i).le (non i j)]

end MathlibExt.Probability.HitTableKillingDeficitCalibration
