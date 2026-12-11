/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.HighRateReedSolomonLists
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Full-length list examples

The radius in the power family is rounded up: for $a=4$ and $b=8$ it is six, not five.
As a small independent check, the full-length ternary dimension-one code is the three constant
words. The center $012$ is at distance two from each of them and at distance one from none.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace HighRateReedSolomonListsTest

open Cslib.CodingTheory Cslib.CodingTheory.HighRateReedSolomonLists ReedSolomon Module Finset

open scoped Classical in
/-- **Rounded high-rate obstruction at length 4096.**
Over the field of $2^{12}$ elements there is a full-length Reed–Solomon code of dimension
$4088$ and distance $9$ with at least $64$ codewords at distance at most $6$ from one center.
Thus the radius is strictly above $9/2$ and the code rate is $511/512$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.8(2), p. 265; The exercise asks for a high-rate family, not this numerical
instance. Here the field of order 4096 gives dimension 4088, distance nine and a radius-six list
with at least 64 distinct words. -/
theorem length_4096 :
    let K := GaloisField 2 12
    letI : Fintype K := Fintype.ofFinite _
    ∃ α : Fin 4096 ≃ K, finrank K (code α 4088) = 4088 ∧ (code α 4088).minDist = 9 ∧
      ∃ y, 64 ≤ hits (words α 4088) 6 y := by
  classical
  obtain ⟨α, hdim, hdist, _, y, hlist⟩ := power_family 4 3 (by decide) (by decide)
  exact ⟨α, hdim, hdist, y, hlist⟩

private abbrev F := ZMod 3
private abbrev α : Fin 3 ≃ F := Equiv.refl _
private def constants : Finset (Fin 3 → F) := (univ : Finset F).image (fun a _ ↦ a)

private lemma all_constants : words α 1 = constants := by
  classical
  apply eq_of_subset_of_card_le
  · intro c hc
    have hc' : c ∈ code α 1 := (mem_filter.mp hc).2
    obtain ⟨p, hp, rfl⟩ := mem_code.mp hc'
    have he : p = Polynomial.C (p.coeff 0) := by
      by_cases hz : p = 0
      · simp [hz]
      apply Polynomial.eq_C_of_natDegree_eq_zero
      have := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hp
      omega
    refine mem_image.mpr ⟨p.coeff 0, mem_univ _, ?_⟩
    calc
      _ = encode α (Polynomial.C (p.coeff 0)) := by funext i; simp [encode]
      _ = _ := congrArg (encode α) he.symm
  · rw [show (words α 1).card = 3 by
          unfold words
          rw [LinearCode.card_filter_mem, finrank_code α.injective (by decide), ZMod.card, pow_one]]
    decide +kernel

example : hits (words α 1) 2 α = 3 ∧ hits (words α 1) 1 α = 0 := by
  rw [all_constants]; decide +kernel

-- All 27 centers, not only the special center 012: the mean radius-two list has size 19/9.
example : ((∑ y, hits (words α 1) 2 y : ℕ) : ℝ) / 27 = 19 / 9 := by
  rw [all_constants]
  have h := mean_hits constants 2
  rw [show constants.card = 3 by decide, ZMod.card] at h
  norm_num [sum_range_succ] at h ⊢
  exact h

end HighRateReedSolomonListsTest
