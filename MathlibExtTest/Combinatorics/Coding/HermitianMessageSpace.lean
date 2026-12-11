/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.HermitianMessageSpace
import Mathlib.Tactic

open MathlibExt.Combinatorics.Coding.HermitianMessages MvPolynomial Module Finset

namespace MathlibExtTest.Combinatorics.Coding.HermitianMessageSpace

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
example : finrank (ZMod 5) (messages (ZMod 5) 5 1) = 3 ∧
    finrank (ZMod 5) (messages (ZMod 5) 5 7) = 33 :=
  ⟨(dimension _ 5 1).2, (dimension _ 5 7).2⟩

/-- **The eight-point affine Hermitian code.** Over a quadratic extension of the binary field
with decidable equality and an enumeration, evaluating affine messages gives dimension three
and all distinct words disagree on at least five points out of eight. Some nonzero image word
has weight exactly five, so the bound is attained.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.23(4)–(6), p. 111. The exercise asks for parameter
bounds and gives no tight binary-base example. Here the eight-point affine code has dimension
three and an exhibited weight-five word attains the lower bound. -/
public theorem eight_point_code (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] (hq : finrank (ZMod 2) K = 2) :
    let ev := encode K 2 1
    Fintype.card (Points K 2) = 8 ∧ finrank K ev.range = 3 ∧
      (∀ u ∈ ev.range, ∀ v ∈ ev.range, u ≠ v → 5 ≤ hammingDist u v) ∧
      ∃ w ∈ ev.range, hammingNorm w = 5 := by
  classical
  intro ev
  have h := low_degree_parameters (ZMod 2) K hq (ℓ := 1) (by rw [ZMod.card]; decide)
  rw [ZMod.card] at h
  refine ⟨h.1, h.2.2.1.trans (by decide), ?_, ?_⟩
  · have ha := affine_distance (ZMod 2) K hq
    rw [ZMod.card] at ha; exact ha
  have hc : Fintype.card K = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hq, ZMod.card]; decide
  obtain ⟨y, hy⟩ := Algebra.trace_surjective (ZMod 2) K 1
  have hy' : y ^ 2 + y = 1 := by
    have ht := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) K y
    rw [hy, map_one, hq, Nat.card_zmod] at ht
    simpa [sum_range_succ, add_comm] using ht.symm
  let f : MvPolynomial (Fin 2) K := X 1 - C y
  have hf : f ∈ messages K 2 1 := (mem_messages _).mpr (by
    have hl : f.totalDegree ≤ 1 := (totalDegree_sub_C_le ..).trans (totalDegree_X 1).le
    exact ⟨(degreeOf_le_totalDegree _ _).trans (hl.trans (by decide)), hl⟩)
  let w := ev ⟨f, hf⟩
  refine ⟨w, ⟨_, rfl⟩, ?_⟩
  let T := {z : Points K 2 // w z = 0}
  have hz (z : Points K 2) : w z = 0 ↔ z.val 1 = y := by
    change eval z.val (X 1 - C y) = 0 ↔ _; rw [map_sub, eval_X, eval_C, sub_eq_zero]
  let E : Kˣ ≃ T := {
    toFun x := ⟨⟨![↑x,y], hy'.trans (by
      simpa [hc] using (FiniteField.pow_card_sub_one_eq_one (x : K) x.ne_zero).symm)⟩,
      (hz _).mpr rfl⟩
    invFun z := Units.mk0 (z.val.val 0) (fun hh ↦ by
      have hp := z.val.property; rw [(hz _).mp z.property, hy', hh] at hp; simp at hp)
    left_inv _ := Units.ext rfl
    right_inv z := by apply Subtype.ext; apply Subtype.ext; funext i; fin_cases i
                      · rfl
                      · exact ((hz _).mp z.property).symm }
  have hT : Fintype.card T = 3 := (Fintype.card_congr E.symm).trans (by rw [Fintype.card_units, hc])
  have hs := card_filter_add_card_filter_not (s := univ) (fun z ↦ w z = 0)
  rw [← Fintype.card_subtype, card_univ] at hs
  change Fintype.card T + hammingNorm w = Fintype.card (Points K 2) at hs
  rw [h.1, hT] at hs; omega

end MathlibExtTest.Combinatorics.Coding.HermitianMessageSpace
