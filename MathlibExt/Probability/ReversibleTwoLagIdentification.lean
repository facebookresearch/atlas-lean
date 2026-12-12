/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Identifiability from two- and three-step tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition powers of finite walks, pp. 35–37. Vadhan studies powers of finite walk
matrices. The two-lag inverse result and nonreversible obstruction are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReversibleTwoLagIdentification
open Finset Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Weighted detailed balance for a transition table.** Give both candidates the
same strictly positive reference masses. At each ordered pair compare the forward and
reversed weighted entry. Normalization of the masses is unnecessary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition powers of finite walks, pp. 35–37. Vadhan describes finite transition
matrices, including symmetric regular-walk examples. This predicate specifies common weighted
reversibility. -/
def balanced (m : I → ℝ) (P : Matrix I I ℝ) := ∀ i j,m i*P i j=m j*P j i

private theorem kill (m : I → ℝ) (pos : ∀ i, 0 < m i) (P D : Matrix I I ℝ) (rev : balanced m P)
    (zero : P ^ 2 * D = 0) : P*D=0 := by
  ext i j; change (P*D) i j=0
  have energy : (∑ a,m a*((P*D) a j)^2)=0 := by
    have cell a : m a*((P*D) a j)^2=∑ b,m b*D b j*(P b a*(P*D) a j) := by
      rw [sq,← mul_assoc]; nth_rw 1 [Matrix.mul_apply]; rw [mul_sum,sum_mul]; apply sum_congr rfl
      intro b _; calc m a*(P a b*D b j)*(P*D) a j=(m a*P a b)*D b j*(P*D) a j := by ring
                      _ = _ := by rw [rev]; ring
    simp_rw [cell]; rw [sum_comm]; simp_rw [← mul_sum]
    change (∑ b,m b*D b j*(P*(P*D)) b j)=0
    rw [← Matrix.mul_assoc,← sq,zero]; simp
  have h := (sum_eq_zero_iff_of_nonneg
    (fun a _ ↦ mul_nonneg (pos a).le (sq_nonneg ((P*D) a j)))).mp energy i (mem_univ _)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (pos i).ne')

/-- **One-step identification from the second and third powers.** Two real tables
on a finite state set that satisfy detailed balance with the same positive masses are
identical if and only if both their two-step and three-step tables agree. Singular
matrices are included, so no division by a transition eigenvalue is required. The
algebra does not need row normalization; for stochastic rows these are the observed
transition probabilities at the two lags.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition powers of finite walks, pp. 35–37. Vadhan uses powers of a walk matrix to
describe endpoint distributions. The singular two-lag identification criterion under common
detailed balance is proved here. -/
theorem identify (m : I → ℝ) (pos : ∀ i, 0 < m i) (P Q : Matrix I I ℝ)
    (p : balanced m P) (q : balanced m Q) : (P^2=Q^2 ∧ P^3=Q^3) ↔ P=Q := by
  constructor
  · rintro ⟨two,three⟩; let D := P-Q
    have z : P^2*D=0 := by
      dsimp [D]; rw [mul_sub,← pow_succ,two,← pow_succ,three,sub_self]
    have pe := kill m pos P D p z; have qe := kill m pos Q D q (two ▸ z)
    have d2 : D^2=0 := by rw [sq]; change (P-Q)*D=0; rw [sub_mul,pe,qe,sub_self]
    have dr : balanced m D := by intro i j; dsimp [D]; rw [mul_sub,mul_sub,p i j,q i j]
    have de := kill m pos D (1 : Matrix I I ℝ) dr (by rw [d2,zero_mul]); rw [mul_one] at de
    exact sub_eq_zero.mp de
  · rintro rfl; exact ⟨rfl,rfl⟩

/-- **Positive stochastic tables with indistinguishable longer lags.** On three
states there are distinct strictly positive row-stochastic tables whose powers agree
at every length at least two. One-step ambiguity can therefore persist even if all
these lags are available without a common reversibility constraint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition powers of finite walks, pp. 35–37. Vadhan discusses finite directed walk
matrices. The positive three-state aliasing example is proved here. -/
theorem aliases : ∃ P Q : Matrix (Fin 3) (Fin 3) ℝ,P≠Q ∧
    (∀ i j,0<P i j ∧ 0<Q i j) ∧ (∀ i,(∑ j,P i j)=1 ∧ (∑ j,Q i j)=1) ∧ ∀ n,P^(n+2)=Q^(n+2) := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ 1/3
  let P : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ Q i j+ ![1,-1,0] i* ![1,1,-2] j/12
  have product (A B : Matrix (Fin 3) (Fin 3) ℝ) i j : (A*B) i j=
      A i 0*B 0 j+A i 1*B 1 j+A i 2*B 2 j := by
    rw [Matrix.mul_apply]; simp [Fin.sum_univ_succ]; ring
  have sqP : P*P=Q := by ext i j; rw [product]; fin_cases i <;> fin_cases j <;> norm_num [P,Q]
  have step : P*Q=Q ∧ Q*Q=Q := by
    constructor <;> ext i j <;> rw [product] <;> fin_cases i <;> fin_cases j <;> norm_num [P,Q]
  refine ⟨P,Q,?_,?_,?_,?_⟩
  · intro eq; have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) eq; norm_num [P,Q] at e
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [P,Q]
  · intro i; fin_cases i <;> norm_num [P,Q,Fin.sum_univ_succ]
  · have both n : P^(n+2)=Q ∧ Q^(n+2)=Q := by
      induction n with
      | zero => simp only [Nat.zero_add,sq]; exact ⟨sqP,step.2⟩
      | succ k ih => rw [pow_succ' P (k+2),pow_succ' Q (k+2),ih.1,ih.2]; exact step
    exact fun n ↦ (both n).1.trans (both n).2.symm

end MathlibExt.Probability.ReversibleTwoLagIdentification
