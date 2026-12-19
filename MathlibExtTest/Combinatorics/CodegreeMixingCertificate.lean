/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CodegreeMixingCertificate
import Mathlib.Tactic

/-! # Ordered walks, simple cycles, and equality in the mixing certificate

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.1, Lemma 4.15 pp. 89–90, gives expander mixing. These
examples check the separate codegree certificate, including unequal side sizes. -/

open Finset Matrix MathlibExt.Combinatorics.CodegreeMixing

private def complete (_ : Fin 2) : Finset (Fin 3) := univ
private def matching (i : Bool) : Finset Bool := {i}

example : walks complete = 36 ∧ cycles complete = 3 := by decide +kernel
example : walks matching = 2 ∧ cycles matching = 0 := by decide +kernel

example : walks complete = 4 * cycles complete + 18 + 6 := by
  simpa using correction complete (d := 3) (e := 2) (by decide +kernel) (by decide +kernel)

-- For the diagonal matching, the edge fraction between equal singletons is 1/2, not 1/4.
-- Its normalized trace excess is 1, so the certified upper bound of 1/4 is attained.
example : let a : ℝ := 1 / 2
    |a - a * a| = √(√((walks matching : ℝ) - 1)) * √(a * (1 - a)) * √(a * (1 - a)) := by
  have h : walks matching = 2 := by decide +kernel
  norm_num [h, Real.sqrt_mul, Real.sqrt_div]

example (x : Bool → ℝ) (hx : ∑ i, x i = 0) :
    let a : Matrix Bool Bool ℝ := fun i j ↦ if j ∈ (matching i) then 1 else 0
    (x ᵥ* a) ⬝ᵥ (x ᵥ* a) = x ⬝ᵥ x := by
  simpa using constant_codegrees matching (d := 1) (l := 0) (by decide +kernel)
    (by decide +kernel) x hx

-- The public mixing bound applied to the diagonal matching with `S = T = {true}`: the edge
-- fraction is `1/2`, the discrepancy is `1/4`, and `fractions` gives `1/4 ≤ 1/4`.
example :
    let E : ℝ := ∑ i ∈ ({true} : Finset Bool), ((matching i ∩ {true}).card : ℝ)
    let a : ℝ := ({true} : Finset Bool).card / (Fintype.card Bool : ℝ)
    E / ((Fintype.card Bool : ℝ) * 1) = 1 / 2 ∧
    |E / ((Fintype.card Bool : ℝ) * 1) - a * a| = 1 / 4 ∧
    √(√((walks matching : ℝ) / ((1 : ℝ) * 1) ^ 2 - 1)) * √(a * (1 - a)) * √(a * (1 - a)) = 1 / 4 ∧
    |E / ((Fintype.card Bool : ℝ) * 1) - a * a| ≤
      √(√((walks matching : ℝ) / ((1 : ℝ) * 1) ^ 2 - 1)) * √(a * (1 - a)) * √(a * (1 - a)) := by
  intro E a
  have hw : walks matching = 2 := by decide +kernel
  have hE : E = 1 := by simp [E, matching]
  have ha : a = 1 / 2 := by simp [a]
  have hr : √(a * (1 - a)) * √(a * (1 - a)) = 1 / 4 := by
    rw [Real.mul_self_sqrt (by rw [ha]; norm_num), ha]; norm_num
  have hb : √(√((walks matching : ℝ) / ((1 : ℝ) * 1) ^ 2 - 1)) = 1 := by norm_num [hw]
  refine ⟨by rw [hE]; norm_num, by rw [hE, ha]; norm_num [abs_of_pos], by rw [hb, one_mul, hr], ?_⟩
  have hf := fractions matching (d := 1) (e := 1) (by decide +kernel) (by norm_num)
    (by decide +kernel) {true} {true}
  simp only [Nat.cast_one] at hf
  exact hf

-- A `2 × 4` biregular incidence with unequal degrees `d = 2`, `e = 1` and nonzero excess:
-- `walks = 8 > (d e)^2 = 4`, and `normalized` gives the two-step trace `8 / 2^2 = 2`.
private def twoByFour (i : Fin 2) : Finset (Fin 4) := if i = 0 then {0, 1} else {2, 3}

example : walks twoByFour = 8 ∧ cycles twoByFour = 0 := by decide +kernel

example :
    let K : Matrix (Fin 2) (Fin 2) ℝ := fun i k ↦ (twoByFour i ∩ twoByFour k).card / ((2 : ℝ) * 1)
    (K ^ 2).trace = 2 ∧ (K ^ 2).trace - 1 = 1 := by
  intro K
  have hw : walks twoByFour = 8 := by decide +kernel
  have h := normalized twoByFour (d := 2) (e := 1) (by decide +kernel) (by decide +kernel)
    (by norm_num)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have ht : (K ^ 2).trace = 2 := by
    rw [show (K ^ 2).trace = (walks twoByFour : ℝ) / ((2 : ℝ) * 1) ^ 2 from h.1, hw]; norm_num
  exact ⟨ht, by rw [ht]; norm_num⟩
