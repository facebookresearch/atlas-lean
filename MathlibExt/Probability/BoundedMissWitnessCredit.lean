/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Finite-depth exact witness credits from consecutive misses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, assignment-witness sampling, pp. 29–30. Vadhan samples through witnessing clauses. The
depth obstruction and interpolation construction for bounded miss-prefix payments are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BoundedMissWitnessCredit
open Polynomial Finset

/-- **Expected signed payments for consecutive misses.** On a run of independent
probes with miss probability $x$, the payment at depth $j$ is triggered by its first $j$
misses. Include the depth-zero payment, which is always triggered. Payments can be signed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, assignment-witness sampling, pp. 29–30. Vadhan samples through witnessing clauses. A
finite signed schedule based on miss prefixes is modeled here. -/
noncomputable def payments (d : ℕ) (c : ℕ → ℝ) := ∑ j ∈ range (d+1),C (c j)*X^j

/-- **One less than the number of possible miss rates is the optimal universal depth.**
On a nonempty finite list of distinct real miss probabilities below one, target the
reciprocal hit probability at each rate. There is a signed prefix-payment schedule of
depth $d$ precisely when $d+1$ is at least the number of rates. The resulting credit
polynomial at minimum depth is unique. Probabilities are nonnegative in the probing
interpretation, though the interpolation statement only needs them to differ from one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, assignment-witness sampling, pp. 29–30. Vadhan represents a covered assignment by its
witnesses. The exact bounded-depth obstruction and attaining payment schedule for a finite grid
are proved here. -/
theorem depth {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) (inj : Function.Injective x)
    (hit : ∀ i, x i ≠ 1) :
    let n := Fintype.card I
    let fits := fun P : ℝ[X] ↦ ∀ i,P.eval (x i)=1/(1-x i)
    (∀ d : ℕ,(∃ c,fits (payments d c)) ↔ n ≤ d+1) ∧
      ∃ P : ℝ[X],fits P ∧ P.natDegree=n-1 ∧ ∀ Q : ℝ[X],fits Q → Q.natDegree < n → Q=P := by
  classical
  intro n fits
  have pos : 0 < n := Fintype.card_pos
  let R := Lagrange.interpolate univ x (fun i ↦ 1/(1-x i))
  have rf : fits R := fun i ↦ Lagrange.eval_interpolate_at_node _ inj.injOn (mem_univ i)
  have rn : R≠0 := by
    intro eq; let i : I := Classical.arbitrary I; have h := rf i; rw [eq,eval_zero] at h
    exact (one_div_ne_zero (sub_ne_zero.mpr (hit i).symm)) h.symm
  have small : R.natDegree < n := by
    have h := Lagrange.degree_interpolate_lt (s := univ) (fun i ↦ 1/(1-x i)) inj.injOn
    change R.degree < (n : WithBot ℕ) at h; rw [degree_eq_natDegree rn] at h; exact_mod_cast h
  have lower (P : ℝ[X]) (f : fits P) : n ≤ P.natDegree+1 := by
    by_contra! less
    let Q : ℝ[X] := (1-X)*P-1
    have eval i : Q.eval (x i)=0 := by simp [Q,f i,sub_ne_zero.mpr (hit i).symm]
    have deg : Q.natDegree < n := by
      have d := natDegree_sub_le ((1-X)*P) 1
      have e := Polynomial.natDegree_mul_le (p := (1-X : ℝ[X])) (q := P)
      have bnd := natDegree_sub_le (1 : ℝ[X]) X; simp only [natDegree_one,natDegree_X] at *
      dsimp only [Q]; omega
    have bad := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q inj eval deg
    have h := congrArg (Polynomial.eval (1:ℝ)) bad; simp [Q] at h
  have repr (d : ℕ) (h : R.natDegree ≤ d) : payments d R.coeff=R := by
    calc payments d R.coeff = ∑ i ∈ range (R.natDegree+1),C (R.coeff i)*X^i := by
           unfold payments; symm; apply sum_subset (range_mono (by omega)); intro i _ hi
           rw [coeff_eq_zero_of_natDegree_lt (by simp only [mem_range,not_lt] at hi; omega)]; simp
         _ = R := R.as_sum_range_C_mul_X_pow.symm
  have degPay d c : (payments d c).natDegree ≤ d := by
    unfold payments; apply Polynomial.natDegree_sum_le_of_forall_le; intro j hj
    exact (natDegree_C_mul_X_pow_le ..).trans (Nat.le_of_lt_succ (mem_range.mp hj))
  refine ⟨?_,R,rf,by have h := lower R rf; omega,?_⟩
  · intro d; constructor
    · rintro ⟨c,f⟩; exact (lower _ f).trans (Nat.add_le_add_right (degPay d c) 1)
    · intro cap; refine ⟨R.coeff,?_⟩; rw [repr d (by omega)]; exact rf
  · intro Q qf dq; apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq Q R inj
    · exact fun i ↦ (qf i).trans (rf i).symm
    · exact max_lt dq small

end MathlibExt.Probability.BoundedMissWitnessCredit
