/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Ticket floors for joint masks in a paired implication sampler

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines averaging samplers in terms of bounded tests. The
integral support-floor criterion for a bank of implication-constrained reports is local.
-/

@[expose] public section

namespace MathlibExt.Probability.ImplicationSamplerSupportFloor
open Finset

/-- **The admissible joint masks of a bank of ordered binary reports.**
A mask lists the reports that fire. A directed audit from $i$ to $j$ prohibits firing
$i$ without $j$ on the same seed. At fixed firing probabilities in increasing order
this is the coupling that minimizes disagreement on the audited pair. The relation
need not be transitive, and the menu includes the all-off and all-on masks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan uses shared seeds to generate a list of observations. The
implication-constrained mask bank is defined here. -/
def menu {I : Type*} [Fintype I] [DecidableEq I] (R : I → I → Prop) [DecidableRel R] :=
  (univ : Finset (Finset I)).filter (fun S ↦ ∀ i j,R i j → i∈S → j∈S)

private def count {I : Type*} [DecidableEq I] (A : Finset (Finset I)) (p : Finset I → ℕ) (i : I) :=
  ∑ S∈A,if i∈S then p S else 0

private theorem counts_add {I : Type*} [DecidableEq I] (A : Finset (Finset I))
    (p q : Finset I → ℕ) (i : I) :
    count A (fun S ↦ p S+q S) i=count A p i+count A q i := by
  simp only [count,←sum_add_distrib]; apply sum_congr rfl; intro S _; split_ifs <;> omega

/-- **Exact ticket budget for giving every legal mask a floor under directed pair audits.**
There are $N$ equally weighted tickets, and report $i$ must fire on precisely $m_i$ of
them. Require an arbitrary prescribed minimum number of copies of each legal mask.
Deduct those reservations from the total and from each marginal. Completion is possible
exactly when the reservations fit, every residual marginal fits in the unused bank,
and residual marginals are ordered along every audited edge. In particular the floor
may be positive on every legal mask, including mutually incomparable ones; there is no
requirement that all masks in the completed bank form a single nested chain. The same
new tickets must complete every audit and every individual firing rate at once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines averaging samplers by their behavior under bounded
tests. Completing joint bit-ticket quotas under paired implication audits is local. -/
theorem completion {I : Type*} [Fintype I] [DecidableEq I] (R : I → I → Prop) [DecidableRel R]
    (N : ℕ) (m : I → ℕ) (reserve : Finset I → ℕ) :
    let A := menu R; let B := ∑ S∈A,reserve S
    let used := fun i ↦ ∑ S∈A,if i∈S then reserve S else 0
    (∃ p : Finset I → ℕ,(∀ S∈A,reserve S≤p S) ∧ (∑ S∈A,p S)=N ∧
      ∀ i,(∑ S∈A,if i∈S then p S else 0)=m i) ↔
      B≤N ∧ (∀ i,used i≤m i ∧ m i-used i≤N-B) ∧
        ∀ i j,R i j → m i-used i≤m j-used j := by
  classical
  intro A B used
  change (∃ p : Finset I → ℕ,(∀ S∈A,reserve S≤p S) ∧ (∑ S∈A,p S)=N ∧ ∀ i,count A p i=m i) ↔ _
  constructor
  · rintro ⟨p,floor,total,hits⟩; let q := fun S ↦ p S-reserve S
    have eq (S) (h : S∈A) : reserve S+q S=p S := Nat.add_sub_of_le (floor S h)
    have sum : B + (∑ S∈A,q S) = N := by
      dsimp only [B]; rw [←total,←sum_add_distrib]; exact sum_congr rfl eq
    have each (i) : used i+count A q i=m i := by
      change count A reserve i+count A q i=m i; rw [←counts_add,←hits]
      dsimp only [count]; apply sum_congr rfl; intro S h; rw [eq S h]
    have raw (i) : count A q i≤∑ S∈A,q S := sum_le_sum (fun S _ ↦ by split_ifs <;> omega)
    have order (i j) (r : R i j) : count A q i≤count A q j := by
      apply sum_le_sum; intro S h; have valid := (mem_filter.mp h).2 i j r
      split_ifs <;> first | omega | tauto
    refine ⟨by omega,fun i ↦ ?_,fun i j r ↦ ?_⟩
    · have z := each i; have v := raw i; omega
    · have x := each i; have y := each j; have z := order i j r; omega
  · rintro ⟨room,bound,order⟩; let K := N-B; let d := fun i ↦ m i-used i
    let M := fun t : ℕ ↦ univ.filter (fun i ↦ t<d i)
    have legal (t) : M t∈A := by
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; intro i j r hi
      exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hi).2).trans_le (order i j r)⟩
    let q := fun S : Finset I ↦ ∑ t∈range K,if M t=S then 1 else 0
    have total : ∑ S∈A,q S=K := by dsimp [q]; rw [sum_comm]; simp [sum_ite_eq,legal]
    have hits (i) : count A q i=d i := by
      have f (S : Finset I) : (if i∈S then q S else 0) =
          ∑ t∈range K,if M t=S ∧ i∈M t then 1 else 0 := by
        dsimp [q]; by_cases hi : i∈S
        · simp only [hi,ite_true]; apply sum_congr rfl; intro t _; split_ifs <;> grind
        · simp only [hi,ite_false]; symm; apply sum_eq_zero; intro t _; split_ifs <;> grind
      dsimp only [count]; simp_rw [f]; rw [sum_comm]
      have g (t : ℕ) : (∑ S∈A,if M t=S ∧ i∈M t then 1 else 0)=if t<d i then 1 else 0 := by
        have e : i∈M t ↔ t<d i := by simp [M]
        by_cases h : t<d i <;> simp [e,h,legal]
      simp_rw [g]; have sub : range (d i)⊆range K := range_mono (bound i).2
      simp_rw [←mem_range]; rw [sum_ite_mem,inter_eq_right.mpr sub]; simp
    refine ⟨fun S ↦ reserve S+q S,fun _ _ ↦ Nat.le_add_right ..,?_,?_⟩
    · rw [sum_add_distrib,total]; change B+(N-B)=N; omega
    · intro i; rw [counts_add,hits]; change used i+(m i-used i)=m i
      exact Nat.add_sub_of_le (bound i).1

end MathlibExt.Probability.ImplicationSamplerSupportFloor
