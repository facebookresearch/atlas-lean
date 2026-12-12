/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.SquareZeroTupleLift
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.NormNum

/-! # Mixed obstructions and simultaneous corrections in iterated dual numbers -/

noncomputable section

open Ideal.Quotient

namespace SquareZeroTupleLiftTest

private abbrev Inner := DualNumber ℚ
private abbrev Outer := DualNumber Inner

local instance : CommRing Inner := TrivSqZeroExt.commRing
local instance : CommRing Outer := TrivSqZeroExt.commRing

private def inner : Inner := TrivSqZeroExt.inr 1
private def eps : Outer := TrivSqZeroExt.inl inner
private def eta : Outer := TrivSqZeroExt.inr 1

private theorem eps_sq : eps * eps = 0 := by
  have h : inner * inner = 0 := TrivSqZeroExt.inr_mul_inr ℚ _ _
  calc
    eps * eps = (TrivSqZeroExt.inl (inner * inner) : Outer) :=
      TrivSqZeroExt.inl_mul_inl Inner inner inner
    _ = 0 := by rw [h, TrivSqZeroExt.inl_zero]

private theorem eta_sq : eta * eta = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem mixed_read : eps * eta = (TrivSqZeroExt.inr inner : Outer) := by
  rw [eps, eta, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]

private theorem mixed_ne_zero : eps * eta ≠ 0 := by
  intro h
  have hread := congrArg (fun x : Outer ↦ x.snd.snd) (mixed_read.symm.trans h)
  change (1 : ℚ) = 0 at hread
  norm_num at hread

private def mixedIdeal : Ideal Outer := Ideal.span {eps * eta}

private theorem mixed_mem : eps * eta ∈ mixedIdeal := Ideal.subset_span (Set.mem_singleton _)

private theorem mixedIdeal_sq : mixedIdeal ^ 2 = ⊥ := by
  have hz : (eps * eta) ^ 2 = 0 := by
    rw [mul_pow, pow_two eps, eps_sq, zero_mul]
  rw [mixedIdeal, Ideal.span_singleton_pow, hz, Ideal.span_singleton_zero]

private theorem annihilates_mixed (t : mixedIdeal) :
    eps * (t : Outer) = 0 ∧ eta * (t : Outer) = 0 := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp t.property
  change (t : Outer) = (eps * eta) * r at hr
  rw [hr, ← mul_assoc eps, ← mul_assoc eps, eps_sq, zero_mul, zero_mul]
  rw [← mul_assoc eta, mul_comm eps eta, ← mul_assoc eta, eta_sq, zero_mul, zero_mul]
  exact ⟨rfl, rfl⟩

private def bad : Bool → Outer
  | false => eps
  | true => eta

private def badClass : {x : Bool → Outer ⧸ mixedIdeal // ∀ i j, x i * x j = 0} :=
  ⟨fun i ↦ mk mixedIdeal (bad i), by
    intro i j
    rw [← map_mul]
    cases i <;> cases j
    · simp only [bad, eps_sq, map_zero]
    · exact eq_zero_iff_mem.mpr mixed_mem
    · exact eq_zero_iff_mem.mpr ((mul_comm eta eps).symm ▸ mixed_mem)
    · simp only [bad, eta_sq, map_zero]⟩

example (i : Bool) : ∃ b : Outer, mk mixedIdeal b = badClass.1 i ∧ b ^ 2 = 0 := by
  refine ⟨bad i, rfl, ?_⟩
  cases i <;> simp only [bad, pow_two, eps_sq, eta_sq]

private theorem mixed_read_of_representatives (b : Bool → Outer)
    (hb : ∀ i, mk mixedIdeal (b i) = badClass.1 i) : b false * b true = eps * eta := by
  have hfalse : b false - eps ∈ mixedIdeal := by
    apply eq_zero_iff_mem.mp
    rw [map_sub, hb false]
    exact sub_self _
  have htrue : b true - eta ∈ mixedIdeal := by
    apply eq_zero_iff_mem.mp
    rw [map_sub, hb true]
    exact sub_self _
  have hc : (b false - eps) * (b true - eta) = 0 := by
    have hm := Ideal.mul_mem_mul hfalse htrue
    rw [← pow_two, mixedIdeal_sq, Ideal.mem_bot] at hm
    exact hm
  calc
    b false * b true = eps * eta + eps * (b true - eta) + eta * (b false - eps) +
        (b false - eps) * (b true - eta) := by ring
    _ = eps * eta := by
      rw [(annihilates_mixed ⟨_, htrue⟩).1, (annihilates_mixed ⟨_, hfalse⟩).2, hc]
      simp only [add_zero]

example (b : Bool → Outer) (hb : ∀ i, mk mixedIdeal (b i) = badClass.1 i) :
    b false * b true ≠ 0 := by
  rw [mixed_read_of_representatives b hb]
  exact mixed_ne_zero

example : ¬ ∃ b : Bool → Outer,
    (∀ i, mk mixedIdeal (b i) = badClass.1 i) ∧ ∀ i j, b i * b j = 0 := by
  intro h
  obtain ⟨t, ht⟩ := (exists_pairwise_sq_zero_lift_iff_of_rep (I := mixedIdeal)
    mixedIdeal_sq badClass bad (fun _ ↦ rfl)).mp h
  have hm := ht false true
  change eps * eta = eps * (t true : Outer) + eta * (t false : Outer) at hm
  rw [(annihilates_mixed (t true)).1, (annihilates_mixed (t false)).2, add_zero] at hm
  exact mixed_ne_zero hm

private abbrev outerIdeal : Ideal Outer := TrivSqZeroExt.kerIdeal Inner Inner
private theorem outerIdeal_sq : outerIdeal ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq _ _
private theorem eta_mem : eta ∈ outerIdeal := (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ _).mpr rfl

private def good (i : Bool) : Outer := if i then eps else eps + eta
private def correction (i : Bool) : outerIdeal := if i then 0 else ⟨eta, eta_mem⟩

private theorem corrected_read (i : Bool) : good i - (correction i : Outer) = eps := by
  cases i <;> simp [good, correction]

private theorem good_equations :
    ∀ i j, good i * good j = good i * (correction j : Outer) + good j * (correction i : Outer) :=
  fun i j ↦ by
    cases i <;> cases j <;>
      simp [good, correction, add_mul, mul_add, eps_sq, eta_sq, mul_comm eta eps]

example : good false * good true ≠ 0 := by
  change (eps + eta) * eps ≠ 0
  rw [add_mul, eps_sq, zero_add, mul_comm eta eps]
  exact mixed_ne_zero

private def goodClass : {x : Bool → Outer ⧸ outerIdeal // ∀ i j, x i * x j = 0} :=
  ⟨fun _ ↦ mk outerIdeal eps, fun _ _ ↦ by rw [← map_mul, eps_sq, map_zero]⟩

private theorem good_rep (i : Bool) : mk outerIdeal (good i) = goodClass.1 i := by
  change mk outerIdeal (good i) = mk outerIdeal eps
  cases i <;> simp [good, eq_zero_iff_mem.mpr eta_mem]

example : ∃ b : Bool → Outer,
    (∀ i, mk outerIdeal (b i) = goodClass.1 i) ∧ ∀ i j, b i * b j = 0 :=
  (exists_pairwise_sq_zero_lift_iff_of_rep (I := outerIdeal) outerIdeal_sq goodClass good
    good_rep).mpr ⟨correction, good_equations⟩

example : (∀ i, mk outerIdeal (good i - (correction i : Outer)) = goodClass.1 i) ∧
    ∀ i j, (good i - (correction i : Outer)) * (good j - (correction j : Outer)) = 0 := by
  have h := pairwise_sq_zero_correction (I := outerIdeal) outerIdeal_sq good correction
    good_equations
  exact ⟨fun i ↦ (h.1 i).trans (good_rep i), h.2⟩

end SquareZeroTupleLiftTest
