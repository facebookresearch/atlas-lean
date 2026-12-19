/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Common constant repair of two coprime periodic words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, alphabet words and Hamming distance, pp. 132–134. Vadhan measures differences between
alphabet words by Hamming distance. The periodic comparison, sharp deficit and equality criterion
are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CoprimePhaseConsensusDefect
open Finset
variable {A : Type*} [DecidableEq A]

/-- **Frequency of a letter across phases.** Count the phases of a periodic word
carrying the given letter and divide by the size of the phase set. In the comparison below
both phase sets are finite and nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, alphabet words and Hamming distance, pp. 132–134. Vadhan treats words as functions on
positions. This normalized phase inventory is defined here. -/
noncomputable def freq {I : Type*} [Fintype I] (x : I → A) (a : A) : ℝ :=
  (∑ i,if x i=a then (1:ℝ) else 0)/Fintype.card I

/-- **Consensus repair over a full joint cycle of coprime periods.** For two words
on a finite nonempty alphabet, compare aligned phases over one complete joint cycle of their
positive coprime periods. Some constant letter minimizes the sum of the two relative repair
distances, and this cost is at most twice their relative disagreement. The exact deficit is
a sum of squares of frequency differences and a nonnegative deficit from the largest pooled
frequency. Equality requires identical letter frequencies, uniform on the common support;
those conditions are also sufficient. Counts always refer to a full cycle.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, alphabet words and Hamming distance, pp. 132–134. Vadhan measures word distance by
coordinate disagreements. The coprime-phase consensus estimate and its deficit formula are proved
here. -/
theorem repair [Fintype A] [Nonempty A] (m n : ℕ) [NeZero m] [NeZero n] (cop : m.Coprime n)
    (x : ZMod m → A) (y : ZMod n → A) :
    let e := ZMod.chineseRemainder cop; let p := freq x; let q := freq y
    let D := (∑ z : ZMod (m*n),if x (e z).1=y (e z).2 then 0 else (1:ℝ))/((m:ℝ)*n)
    let cost := fun a ↦ (1-p a)+(1-q a)
    ∃ b : A,(∀ a,cost b ≤ cost a) ∧ cost b ≤ 2*D ∧
      2*(2*D-cost b)=(∑ a,(p a-q a)^2)+∑ a,(p a+q a)*(p b+q b-(p a+q a)) ∧
      (cost b=2*D ↔ ∀ a,p a=q a ∧ (p a=0 ∨ p a=p b)) := by
  classical
  intro e p q D cost
  let cx := fun a ↦ ∑ i,if x i=a then (1:ℝ) else 0
  let cy := fun a ↦ ∑ j,if y j=a then (1:ℝ) else 0
  have pm : (∑ a,p a)=1 := by
    dsimp [p,freq]; rw [← sum_div,sum_comm]; simp
  have qm : (∑ a,q a)=1 := by
    dsimp [q,freq]; rw [← sum_div,sum_comm]; simp
  have np a : 0 ≤ p a := by dsimp [p,freq]; positivity
  have nq a : 0 ≤ q a := by dsimp [q,freq]; positivity
  have independent : D=1-∑ a,p a*q a := by
    let f := fun (ij : ZMod m × ZMod n) ↦ if x ij.1=y ij.2 then (0:ℝ) else 1
    have perm := Fintype.sum_equiv e.toEquiv (fun z ↦ f (e z)) f (fun _ ↦ rfl)
    have pop : (∑ i : ZMod m,∑ j : ZMod n,if x i=y j then (1:ℝ) else 0)=
        ∑ a,cx a*cy a := by
      calc (∑ i : ZMod m,∑ j : ZMod n,if x i=y j then (1:ℝ) else 0)=∑ i,cy (x i) := by
             apply sum_congr rfl; intro i _; dsimp [cy]
             apply sum_congr rfl; intro j _
             by_cases e : x i=y j <;> simp [e,eq_comm]
           _ = ∑ a,cx a*cy a := by
             dsimp only [cx]; simp_rw [sum_mul]
             rw [sum_comm (f := fun a i ↦ (if x i=a then (1:ℝ) else 0)*cy a)]
             apply sum_congr rfl; intro i _; simp
    have flip i j : (if x i=y j then (0:ℝ) else 1)=1-(if x i=y j then 1 else 0) := by
      split_ifs <;> norm_num
    change (∑ z,f (e z))/_=_; rw [perm,Fintype.sum_prod_type]; dsimp only [f]
    simp_rw [flip,sum_sub_distrib]
    rw [pop]; dsimp [p,q,freq]; simp only [ZMod.card,sum_const,nsmul_eq_mul,mul_one]
    simp_rw [div_mul_div_comm,← sum_div]; dsimp [cx,cy]; simp only [ZMod.card]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne m),Nat.cast_ne_zero.mpr (NeZero.ne n)]
  obtain ⟨b,_,great⟩ := exists_max_image (univ : Finset A) (fun a ↦ p a+q a) univ_nonempty
  let M := p b+q b; have cap a : p a+q a ≤ M := great a (mem_univ _)
  have non a : 0 ≤ (p a+q a)*(M-(p a+q a)) :=
    mul_nonneg (add_nonneg (np _) (nq _)) (sub_nonneg.mpr (cap _))
  have identity : 2*(2*D-cost b)=(∑ a,(p a-q a)^2)+∑ a,(p a+q a)*(M-(p a+q a)) := by
    have cell a : (p a-q a)^2+(p a+q a)*(M-(p a+q a))=M*p a+M*q a-4*(p a*q a) := by ring
    rw [← sum_add_distrib]
    simp only [cell,sum_sub_distrib,sum_add_distrib,← mul_sum,pm,qm,mul_one]
    rw [independent]; dsimp [cost,M]; ring
  have sq := sum_nonneg (s := univ) (fun a _ ↦ sq_nonneg (p a-q a))
  have rem := sum_nonneg (s := univ) (fun a _ ↦ non a)
  refine ⟨b,fun a ↦ by dsimp [cost]; have le := cap a; dsimp [M] at le; linarith,
    by linarith only [identity,sq,rem],identity,?_⟩
  constructor
  · intro eq; rw [eq,sub_self,mul_zero] at identity
    have zero : (∑ a,(p a-q a)^2)=0 := by linarith only [identity,sq,rem]
    have empty : (∑ a,(p a+q a)*(M-(p a+q a)))=0 := by linarith only [identity,sq,rem]
    have same a := sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ sq_nonneg (p a-q a))).mp zero a (mem_univ _)))
    intro a; refine ⟨same a,?_⟩
    have pr := (sum_eq_zero_iff_of_nonneg (fun a _ ↦ non a)).mp empty a (mem_univ _)
    rcases mul_eq_zero.mp pr with z|z
    · left; linarith only [same a,z]
    · right; dsimp [M] at z; linarith only [same a,same b,z]
  · intro uniform; have sqz a : (p a-q a)^2=0 := by rw [(uniform a).1,sub_self]; norm_num
    have rest a : (p a+q a)*(M-(p a+q a))=0 := by
      dsimp [M]; rcases (uniform a).2 with z|z <;> rw [← (uniform a).1,← (uniform b).1,z] <;> ring
    simp only [sqz,rest,sum_const_zero,add_zero] at identity; linarith only [identity]

end MathlibExt.InformationTheory.CoprimePhaseConsensusDefect
