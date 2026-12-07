/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.LocallyIntegerPolynomialLipContinuationTwoPoints
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Polynomial.LowDegreeInterpolant

/-!
# Tests for continuation at two points

The sample on `{0, 1, 3}` has integral interpolants on `{0, 1}` and `{1, 3}` and a
nonintegral combined interpolant. Its shared continuation satisfies polynomial evaluation
divisibility on each restriction at the common point `5`.
-/

open MetaMathlibExt Polynomial

namespace MathlibExtTest.Algebra.LocallyIntegerPolynomialLipContinuationTwoPoints

private def sample (x : ℤ) : ℤ := if x = 3 then 2 else 0

example : (2 : ℤ) ≤ 3 ∧ ∃ g : ℤ → ℤ, g 0 = 0 ∧ g 1 = 0 ∧ g 3 = 2 ∧
    (insert 0 (({1} : Set ℤ) ∪ {x | Int.gcd x 3 = 1})).domRestrict g ∈
      lipSubring (insert 0 (({1} : Set ℤ) ∪ {x | Int.gcd x 3 = 1})) ∧
    (insert 3 (({1} : Set ℤ) ∪ {x | Int.gcd x 3 = 1})).domRestrict g ∈
      lipSubring (insert 3 (({1} : Set ℤ) ∪ {x | Int.gcd x 3 = 1})) ∧
    5 ∣ g 5 ∧ 2 ∣ g 5 - 2 := by
  classical
  have ha : interpolationPoly (insert 0 {1}) sample ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    apply mem_lifts_of_degree_lt_of_eval_eq _ _ (degree_interpolationPoly_lt _ _) 0
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [eval_interpolationPoly sample (by simp)]
      norm_num [sample]
    · have hx1 : x = 1 := Finset.mem_singleton.mp hx
      subst x
      rw [eval_interpolationPoly sample (by simp)]
      norm_num [sample]
  have hb : interpolationPoly (insert 3 {1}) sample ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    apply mem_lifts_of_degree_lt_of_eval_eq _ _ (degree_interpolationPoly_lt _ _)
      (Polynomial.X - C 1 : ℤ[X])
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [eval_interpolationPoly sample (by simp)]
      norm_num [sample]
    · have hx1 : x = 1 := Finset.mem_singleton.mp hx
      subst x
      rw [eval_interpolationPoly sample (by simp)]
      norm_num [sample]
  have hab : interpolationPoly (insert 0 (insert 3 {1})) sample ∉
      Polynomial.lifts (Int.castRingHom ℚ) := by
    intro h
    obtain ⟨p, hp⟩ := (mem_lifts _).mp h
    have h0 := eval_interpolationPoly (X := insert 0 (insert 3 {1})) sample (x := 0) (by simp)
    have h3 := eval_interpolationPoly (X := insert 0 (insert 3 {1})) sample (x := 3) (by simp)
    rw [← hp, eval_intCast_map] at h0 h3
    have hp0 : p.eval 0 = 0 := Int.cast_injective (α := ℚ) (by simpa [sample] using h0)
    have hp3 : p.eval 3 = 2 := Int.cast_injective (α := ℚ) (by simpa [sample] using h3)
    have hd := Polynomial.sub_dvd_eval_sub (3 : ℤ) 0 p
    rw [hp3, hp0] at hd
    norm_num at hd
  obtain ⟨hdist, g, hg, hga, hgb⟩ := lip_continuation_two_points {1} 0 3 sample hab ha hb
  have hdist' : (2 : ℤ) ≤ 3 := hdist
  have h0 : g 0 = 0 := by simpa [sample] using hg 0 (by simp)
  have h1 : g 1 = 0 := by simpa [sample] using hg 1 (by simp)
  have h3 : g 3 = 2 := by simpa [sample] using hg 3 (by simp)
  have hV : {x : ℤ | Int.gcd (x - 0) (0 - 3) = 1} = {x | Int.gcd x 3 = 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, sub_zero, zero_sub, Int.gcd_neg]
  rw [Finset.coe_singleton, hV] at hga hgb
  let U := insert 0 (({1} : Set ℤ) ∪ {x | Int.gcd x 3 = 1})
  let W := insert 3 (({1} : Set ℤ) ∪ {x | Int.gcd x 3 = 1})
  have h5U : (5 : ℤ) ∈ U := by norm_num [U]
  have h5W : (5 : ℤ) ∈ W := by norm_num [W]
  let u0 : U := ⟨0, by simp [U]⟩
  let u5 : U := ⟨5, h5U⟩
  let w3 : W := ⟨3, by simp [W]⟩
  let w5 : W := ⟨5, h5W⟩
  obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hga {u0, u5}
  obtain ⟨q, hq⟩ := mem_lipSubring_iff.mp hgb {w3, w5}
  have hp0 : p.eval 0 = g 0 := hp u0 (Finset.mem_insert_self _ _)
  have hp5 : p.eval 5 = g 5 := hp u5 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hq3 : q.eval 3 = g 3 := hq w3 (Finset.mem_insert_self _ _)
  have hq5 : q.eval 5 = g 5 := hq w5 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨hdist', g, h0, h1, h3, hga, hgb, ?_, ?_⟩
  · simpa [hp5, hp0, h0] using Polynomial.sub_dvd_eval_sub (5 : ℤ) 0 p
  · simpa [hq5, hq3, h3] using Polynomial.sub_dvd_eval_sub (5 : ℤ) 3 q

end MathlibExtTest.Algebra.LocallyIntegerPolynomialLipContinuationTwoPoints
