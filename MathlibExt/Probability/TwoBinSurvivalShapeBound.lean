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
# A reversible survival clock diagnosed by its first two bins

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, walk avoidance and restricted transition matrices, pp. 93–97. Vadhan studies walks remaining
in a set by restricted transition matrices. This two-bin diagnostic and its quantitative error
bound are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.TwoBinSurvivalShapeBound
open Finset
variable {I : Type*} [Fintype I]

/-- **Survival from a specified live starting state.** Multiply the preceding live
probabilities by the substochastic transition row. The missing row mass is killing at that
step; the empty horizon always survives.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, walk avoidance and restricted transition matrices, pp. 93–97. Vadhan uses a restricted
transition matrix for avoiding a target. This starting-state survival recursion is defined here.
-/
noncomputable def live (P : I → I → ℝ) : ℕ → I → ℝ
  | 0,_ => 1
  | n+1,i => ∑ j,P i j*live P n j

/-- **Quadratic-horizon error bound from two survival bins.** Start from normalized
nonnegative weights satisfying detailed balance for a finite nonnegative substochastic
kernel. Let $a$ be one-step survival and $V$ the second survival probability minus $a^2$.
Then $V$ is exactly the weighted variance of the row survival probabilities. At horizon $n$
the absolute difference from $a^n$ is at most $n(n-1)V/2$. In particular a zero second-bin
defect characterizes exact geometric survival and constant row survival on positive weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, walk avoidance and restricted transition matrices, pp. 93–97. Vadhan studies the
probability of remaining inside a set along a walk. This reversible two-bin variance test and
global approximation bound are proved here. -/
theorem estimate (P : I → I → ℝ) (p : I → ℝ) (nn : ∀ i j, 0 ≤ P i j) (pn : ∀ i, 0 ≤ p i)
    (unit : (∑ i, p i) = 1) (rev : ∀ i j, p i * P i j = p j * P j i) (row : ∀ i, (∑ j, P i j) ≤ 1) :
    let S := fun n ↦ ∑ i,p i*live P n i; let a := S 1; let V := S 2-a^2
    let d := fun i ↦ (∑ j,P i j)-a
    V=(∑ i,p i*(d i)^2) ∧ (∀ n,|S n-a^n|≤(n:ℝ)*(n-1:ℝ)*V/2) ∧
      ((∀ n,S n=a^n) ↔ ∀ i,0 < p i → (∑ j,P i j)=a) := by
  classical
  intro S a V d; let A := fun (f : I → ℝ) i ↦ ∑ j,P i j*f j
  let u := fun i ↦ ∑ j,P i j; let mean := fun f : I → ℝ ↦ ∑ i,p i*f i
  have mass (f : I → ℝ) : mean (A f)=∑ j,p j*u j*f j := by
    dsimp [A,mean]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
    dsimp [u]; rw [mul_sum,sum_mul]; apply sum_congr rfl; intro i _; rw [← mul_assoc,rev i j]
  have one i : live P 1 i=u i := by simp [live,u]
  have zer : S 0=1 := by simpa [S,live] using unit
  have ma : mean u=a := by dsimp [a,S]; simp_rw [one]; rfl
  have box : 0 ≤ a ∧ a ≤ 1 := by
    rw [← ma]; refine ⟨sum_nonneg (fun i _ ↦ mul_nonneg (pn i) (sum_nonneg (fun j _ ↦ nn i j))),?_⟩
    exact (sum_le_sum (s := univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (row i) (pn i))).trans_eq
      (by simpa using unit)
  have second : S 2=∑ i,p i*(u i)^2 := by
    change mean (A (live P 1))=_; rw [mass]; simp_rw [one]; apply sum_congr rfl; intro i _; ring
  have variance : V=(∑ i,p i*(d i)^2) := by
    have e i : p i*(d i)^2=p i*(u i)^2-2*a*(p i*u i)+a^2*p i := by dsimp [d,u]; ring
    simp_rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum,unit,mul_one]
    change _=_-2*a*mean u+_; rw [ma,← second]; dsimp [V]; ring
  let g := fun n i ↦ live P (n+1) i-a*live P n i
  have start i : g 0 i=d i := by dsimp [g,d,live]; simp
  have next n i : g (n+1) i=A (g n) i := by
    change (∑ j,P i j*live P (n+1) j)-a*(∑ j,P i j*live P n j)=_
    dsimp [A,g]; rw [mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
  let energy := fun f : I → ℝ ↦ ∑ i,p i*(f i)^2
  have shrink (f : I → ℝ) : energy (A f) ≤ energy f := by
    have localB i : (A f i)^2 ≤ A (fun j ↦ (f j)^2) i := by
      have z := sum_nonneg (s := univ) (fun j _ ↦ mul_nonneg (nn i j) (sq_nonneg (f j-A f i)))
      have id j : P i j*(f j-A f i)^2=P i j*(f j)^2-2*A f i*(P i j*f j)+(A f i)^2*P i j := by ring
      simp_rw [id,sum_add_distrib,sum_sub_distrib,← mul_sum] at z
      change 0 ≤ A (fun j ↦ (f j)^2) i-2*A f i*A f i+(A f i)^2*u i at z
      linarith only [z,mul_nonneg (sq_nonneg (A f i)) (sub_nonneg.mpr (row i))]
    apply (sum_le_sum (s := univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (localB i) (pn i))).trans
    change mean (A (fun j ↦ (f j)^2)) ≤ _; rw [mass]; exact sum_le_sum (fun i _ ↦ by
      have le := mul_le_mul_of_nonneg_left (row i) (pn i); change p i*u i ≤ p i*1 at le
      exact mul_le_mul_of_nonneg_right (le.trans_eq (mul_one _)) (sq_nonneg _))
  have en n : energy (g n) ≤ V := by
    induction n with
    | zero => rw [variance]; dsimp [energy]; simp only [start,le_refl]
    | succ n ih => rw [show g (n+1)=A (g n) from funext (next n)]; exact (shrink _).trans ih
  have vn : 0 ≤ V := by rw [variance]; exact sum_nonneg (fun i _ ↦ mul_nonneg (pn i) (sq_nonneg _))
  have corr n : |∑ i,p i*d i*g n i|≤V := by
    have bound (f : I → ℝ) (sg : ℝ) (h : sg=1 ∨ sg= -1) : 2*sg*(∑ i,p i*d i*f i) ≤ V+energy f := by
      rw [variance]; dsimp [energy]; rw [mul_sum,← sum_add_distrib]; apply sum_le_sum; intro i _
      rcases h with rfl|rfl <;> nlinarith only [
        mul_nonneg (pn i) (sq_nonneg (d i-f i)),
        mul_nonneg (pn i) (sq_nonneg (d i+f i))]
    exact abs_le.mpr ⟨by linarith only [bound (g n) (-1) (Or.inr rfl),en n],
      by linarith only [bound (g n) 1 (Or.inl rfl),en n]⟩
  have drift n : |mean (g n)|≤(n:ℝ)*V := by
    induction n with
    | zero =>
      dsimp [mean]; simp_rw [start]; have e : (∑ i,p i*d i)=0 := by
        dsimp [d]; simp_rw [mul_sub,sum_sub_distrib,← sum_mul,unit,one_mul]
        change mean u-a=0; rw [ma,sub_self]
      simp [e]
    | succ n ih =>
      have e : mean (g (n+1))=a*mean (g n)+∑ i,p i*d i*g n i := by
        rw [show g (n+1)=A (g n) from funext (next n),mass]; dsimp [mean]
        rw [mul_sum,← sum_add_distrib]
        apply sum_congr rfl; intro i _; dsimp [d,u]; ring
      rw [e]; apply (abs_add_le ..).trans; rw [abs_mul,abs_of_nonneg box.1]; push_cast
      have z := mul_le_mul_of_nonneg_right box.2 (abs_nonneg (mean (g n)))
      linarith only [z,ih,corr n]
  have err n : |S n-a^n|≤(n:ℝ)*(n-1:ℝ)*V/2 := by
    induction n with
    | zero => simp [zer]
    | succ n ih =>
      have e : S (n+1)-a^(n+1)=mean (g n)+a*(S n-a^n) := by
        dsimp [S,mean,g]; simp only [mul_sub,sum_sub_distrib,pow_succ]
        have lin : (∑ i,p i*(a*live P n i))=a*∑ i,p i*live P n i := by
          rw [mul_sum]; apply sum_congr rfl; intros; ring
        rw [lin]; ring
      rw [e]; apply (abs_add_le ..).trans; rw [abs_mul,abs_of_nonneg box.1]; push_cast
      have z := mul_le_mul_of_nonneg_right box.2 (abs_nonneg (S n-a^n))
      linarith only [z,drift n,ih]
  refine ⟨variance,err,?_⟩; constructor
  · intro all i pos; have zero : V=0 := sub_eq_zero.mpr (all 2); rw [variance] at zero
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (pn i) (sq_nonneg (d i)))).mp
      zero i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left pos.ne'))
  · intro all; have zero : V=0 := by rw [variance]; apply sum_eq_zero; intro i _
                                     rcases eq_or_lt_of_le (pn i) with z|pos; · rw [← z,zero_mul]
                                     simp [d,all i pos]
    intro n; apply sub_eq_zero.mp; apply abs_nonpos_iff.mp; simpa [zero] using err n

end MathlibExt.Probability.TwoBinSurvivalShapeBound
