/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Direction advantage for a walk trajectory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite graph walks and transitions, pp. 35–36; §6.1.1, Definition 6.2, p. 169. Vadhan
describes transition matrices and statistical distance. Forgetting the newest state cannot increase
the distance: this is an instance of Lemma 6.3(5), p. 169, read through Lemma 6.3(7), which relates
statistical difference to half the $\ell_1$ distance.
-/

@[expose] public section
namespace MathlibExt.Probability.WalkArrowPathAdvantage
open Finset
variable {V : Type*} [Fintype V]

/-- **Mass of an ordered trace.** The arguments are the last state and the earlier
states listed newest first. A zero-step trace has only its initial mass; extending a trace
multiplies its mass by a transition probability, keeping the whole history observable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite graph walks and transitions, pp. 35–36; §6.1.1, Definition 6.2, p. 169. Vadhan
describes probability evolution under a finite walk. The trace mass here retains intermediate
states rather than only the terminal marginal. -/
noncomputable def path (m : V → ℝ) (P : V → V → ℝ) : (n : ℕ) → V → (Fin n → V) → ℝ
  | 0,j,_ => m j
  | n+1,j,x => path m P n (x 0) (fun i ↦ x i.succ)*P (x 0) j

/-- **The trajectory's direction signal grows by at most one edge signal per step.**
For finite nonnegative forward and reverse kernels with stochastic rows, assume their
edge masses match after reversing the order, under a common positive stationary law.
The absolute-sum discrepancy on one edge is the total absolute stationary current. On
longer traces it never decreases when another state is revealed, but each increase is
bounded by that one-edge current sum. For normalized starting mass, dividing by two
gives total variation. The recursion also applies to unnormalized positive masses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite graph walks and transitions, pp. 35–36; §6.1.1, Definition 6.2, p. 169. Vadhan
defines finite walks and statistical distance. Forgetting the newest state cannot increase the
distance: this is an instance of Lemma 6.3(5), p. 169, read through Lemma 6.3(7), which relates
statistical difference to half the $\ell_1$ distance. -/
theorem direction (m : V → ℝ) (P Q : V → V → ℝ) (pos : ∀ i, 0 < m i)
    (p : ∀ i j, 0 ≤ P i j) (q : ∀ i j, 0 ≤ Q i j)
    (sp : ∀ i, (∑ j, P i j) = 1) (sq : ∀ i, (∑ j, Q i j) = 1)
    (rev : ∀ i j, m i * Q i j = m j * P j i) :
    let D := fun n ↦ ∑ j,∑ x : Fin n → V,|path m P n j x-path m Q n j x|
    let C := ∑ i,∑ j,|m i*P i j-m j*P j i|
    D 1=C ∧ ∀ n,D n ≤ D (n+1) ∧ D (n+1) ≤ D n+C := by
  classical
  intro D C
  have stat j : (∑ i,m i*Q i j)=m j := by simp_rw [rev,← mul_sum,sp,mul_one]
  have marginal n j : (∑ x : Fin n → V,path m Q n j x)=m j := by
    induction n generalizing j with
    | zero => simp [path]
    | succ n ih => rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ V)),Fintype.sum_prod_type]
                   simp [path,← sum_mul,ih,stat]
  have nn n j x : 0 ≤ path m Q n j x := by
    induction n generalizing j with
    | zero => exact (pos j).le
    | succ n ih => exact mul_nonneg (ih _ _) (q _ _)
  have lift (n) : D (n+1)=∑ i,∑ x : Fin n → V,∑ j,
      |path m P n i x*P i j-path m Q n i x*Q i j| := by
    unfold D; apply Eq.trans (sum_congr rfl (fun j _ ↦ (Equiv.sum_comp
      (Fin.consEquiv (fun _ : Fin (n+1) ↦ V))
      (fun x ↦ |path m P (n+1) j x-path m Q (n+1) j x|)).symm))
    simp_rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,path,Fin.cons_zero,Fin.cons_succ]
    rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
  have edge i : m i*(∑ j,|P i j-Q i j|)=∑ j,|m i*P i j-m j*P j i| := by
    rw [mul_sum]; apply sum_congr rfl; intro j _
    rw [← rev i j,← mul_sub,abs_mul,abs_of_pos (pos i)]
  constructor
  · rw [lift]; simp [path,C,rev]
  · intro n; rw [lift]; constructor
    · apply sum_le_sum; intro i _; apply sum_le_sum; intro x _
      have h := abs_sum_le_sum_abs (fun j ↦ path m P n i x*P i j-path m Q n i x*Q i j) univ
      simpa only [sum_sub_distrib,← mul_sum,sp,sq,mul_one] using h
    · have localB i x j : |path m P n i x*P i j-path m Q n i x*Q i j| ≤
          |path m P n i x-path m Q n i x| * P i j+path m Q n i x*|P i j-Q i j| := by
        rw [show path m P n i x*P i j-path m Q n i x*Q i j=
          (path m P n i x-path m Q n i x)*P i j+path m Q n i x*(P i j-Q i j) by ring]
        simpa only [abs_mul,abs_of_nonneg (p i j),abs_of_nonneg (nn n i x)] using
          abs_add_le ((path m P n i x-path m Q n i x)*P i j) (path m Q n i x*(P i j-Q i j))
      apply le_trans
        (sum_le_sum fun i _ ↦ sum_le_sum fun x _ ↦ sum_le_sum fun j _ ↦ localB i x j)
        (le_of_eq ?_)
      simp_rw [sum_add_distrib,← mul_sum,sp,mul_one]; simp_rw [← sum_mul,marginal,edge]; rfl

end MathlibExt.Probability.WalkArrowPathAdvantage
