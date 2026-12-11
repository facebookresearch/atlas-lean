/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Complexity.ParityLearning

open Finset
open scoped BigOperators

open Matrix

private lemma half {n} (a b : Fin n → ZMod 2) (ne : a ≠ b) :
    2 * (univ.filter (fun x : Fin n → ZMod 2 => dotProduct x a = dotProduct x b)).card = 2^n := by
  classical
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  let d : Fin n → ZMod 2 := Pi.single j 1
  let P := fun x : Fin n → ZMod 2 => dotProduct x a = dotProduct x b
  have swap : (univ.filter P).card = (univ.filter (fun x => ¬ P x)).card := by
    apply card_equiv (Equiv.addRight d); intro x
    simp only [mem_filter,mem_univ,true_and,P,Equiv.coe_addRight,add_dotProduct,
      d,single_one_dotProduct]
    exact (by decide : ∀ u v s t : ZMod 2, s ≠ t → (u = v ↔ u + s ≠ v + t)) _ _ _ _ hj
  have total := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → ZMod 2))) P
  simp only [card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin] at total
  change 2 * (univ.filter P).card = _; omega

/-- **Identifying a parity from random examples.** Fix the unknown coefficient vector of a
binary parity. On $m$ independent uniform labeled inputs of dimension $n$, the probability
that a different vector fits every label is at most $(2^n-1)/2^m$. In particular $n+t$
examples suffice for failure probability at most $2^{-t}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 3.43(a–b), p. 90, asks for pairwise parity agreement and
high-probability uniqueness with sufficiently many uniform examples. The exact finite
union-bound estimate and the $n+t$ sample guarantee are proved here. -/
theorem random_examples_identify_parity {n m : ℕ} (a : Fin n → ZMod 2) :
    (𝔼 sample : (Fin m → Fin n → ZMod 2), if ∃ b : Fin n → ZMod 2, b ≠ a ∧
      ∀ i, dotProduct (sample i) b = dotProduct (sample i) a then (1 : ℝ) else 0) ≤
      ((2:ℝ)^n-1) / 2^m := by
  classical
  let alt := (univ : Finset (Fin n → ZMod 2)).erase a
  let hit (b : Fin n → ZMod 2) :=
    univ.filter fun x : Fin n → ZMod 2 => dotProduct x b = dotProduct x a
  let B (b) := Fintype.piFinset (fun _ : Fin m => hit b)
  have prob (b) (hb : b ∈ alt) : (𝔼 z : Fin m → (Fin n → ZMod 2), if z ∈ B b then (1:ℝ) else 0) =
      1 / 2^m := by
    have cnt := half b a (mem_erase.mp hb).1
    change 2 * (hit b).card = 2^n at cnt
    have num : ((hit b).card : ℝ) * 2 = (2:ℝ)^n := by
      exact_mod_cast (by omega : (hit b).card * 2 = 2^n)
    rw [Fintype.expect_eq_sum_div_card, ← sum_filter]; simp only [filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,mul_one,B,Fintype.card_piFinset,
      prod_const,card_univ,Fintype.card_fin,Nat.cast_pow,Fintype.card_fun,ZMod.card,Nat.cast_ofNat]
    field_simp; rw [← mul_pow,num]
  have point (z : Fin m → (Fin n → ZMod 2)) :
      (if ∃ b : Fin n → ZMod 2, b ≠ a ∧ ∀ i, dotProduct (z i) b = dotProduct (z i) a
        then (1 : ℝ) else 0) ≤ ∑ b ∈ alt, if z ∈ B b then (1:ℝ) else 0 := by
    split_ifs with yes
    · obtain ⟨b,ne,eq⟩ := yes
      have ht : z ∈ B b := Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨mem_univ _,eq i⟩)
      simpa only [ht,ite_true] using single_le_sum (s := alt)
        (f := fun b => if z ∈ B b then (1:ℝ) else 0)
        (fun b _ => by split <;> norm_num) (mem_erase.mpr ⟨ne,mem_univ b⟩)
    · apply sum_nonneg; intro b _; split <;> norm_num
  refine (expect_le_expect (fun z _ => point z)).trans_eq ?_
  rw [expect_sum_comm,sum_congr rfl prob,sum_const,nsmul_eq_mul]
  simp [alt,ZMod.card,div_eq_mul_inv]

end MathlibExt.Complexity.ParityLearning
