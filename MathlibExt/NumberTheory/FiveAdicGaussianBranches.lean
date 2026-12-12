/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.LinearCombination

/-!
# The Gaussian factors of five at its two five-adic branches

## References

* A. Sutherland, *18.785 Number Theory I*, Fall 2025, Lecture 9, Remarks 9.23–9.24.
-/

namespace PadicInt
open Polynomial
local instance fagbInst1 : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma sqrt_neg_one_exists_five : ∃ i : ℤ_[5], i^2 = -1 := by
  let F : (ℤ_[5])[X] := X^2+1
  have he : F.aeval (2 : ℤ_[5]) = 5 := by simp [F]; ring
  have hd : F.derivative.aeval (2 : ℤ_[5]) = 4 := by simp [F]; ring
  have hn : ‖F.aeval (2 : ℤ_[5])‖ < ‖F.derivative.aeval (2 : ℤ_[5])‖^2 := by
    have h4 : ‖(4 : ℤ_[5])‖ = 1 := norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 4)
    rw [he,hd,h4,one_pow]
    exact norm_natCast_lt_one_iff.mpr (by decide : 5 ∣ 5)
  obtain ⟨i,hi,-⟩ := hensels_lemma hn
  refine ⟨i,?_⟩; simpa [F,add_eq_zero_iff_eq_neg] using hi

/-- **The two five-adic Gaussian branches and their principal ideals.**
The roots of $X^2+1$ in the five-adic integers are $i$ and $-i$, where $i$ is uniquely
specified by $i\equiv7\pmod{25}$ and $-i\equiv18\pmod{25}$. For the first root,
$(1+2i)=(5)$ as principal ideals and $1-2i$ is a unit. For the other root the roles of the
two factors are reversed.

Source: A. Sutherland, [*18.785 Number Theory I*, Lecture 9](https://math.mit.edu/classes/18.785/2025/LectureNotes9.pdf), Fall 2025, Remarks 9.23–9.24, p. 8. -/
public theorem five_adic_gaussian_factor_branches :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ i : ℤ_[5], i ^ 2 = -1 ∧ toZModPow 2 i = 7 ∧ toZModPow 2 (-i) = 18 ∧
      (∀ j : ℤ_[5], j ^ 2 = -1 ↔ j = i ∨ j = -i) ∧
      IsUnit (1 - 2*i) ∧ Ideal.span {1 + 2*i} = Ideal.span {(5 : ℤ_[5])} ∧
      IsUnit (1 + 2*(-i)) ∧ Ideal.span {1 - 2*(-i)} = Ideal.span {(5 : ℤ_[5])} := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let g := toZModPow (p := 5) 2
  obtain ⟨z,hz⟩ := sqrt_neg_one_exists_five
  have zz : (g z)^2=-1 := by rw [←map_pow,hz,map_neg,map_one]
  have cases25 : ∀ t : ZMod (5^2), t^2=-1 → t=7 ∨ t=18 := by decide
  have hroot : ∃ i : ℤ_[5], i^2=-1 ∧ g i = 7 := by
    rcases cases25 _ zz with e | e
    · exact ⟨z,hz,e⟩
    · refine ⟨-z,by rwa [neg_sq],?_⟩; rw [map_neg,e]; decide
  obtain ⟨i,hi,hg⟩ := hroot
  have hunit : IsUnit (1-2*i) := by
    by_contra h
    have hi' : 1-2*i ∈ IsLocalRing.maximalIdeal ℤ_[5] := h
    rw [maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at hi'
    obtain ⟨k,hk⟩ := hi'
    have H := congrArg g hk
    simp only [map_sub,map_one,map_mul,hg,show g 2 = 2 from map_natCast g 2,map_natCast] at H
    exact (by decide : ∀ a : ZMod (5^2), 1-2*7 ≠ 5*a) _ H
  have heq : (1+2*i)*(1-2*i)=5 := by linear_combination -4*hi
  have hid : Ideal.span {1+2*i} = Ideal.span {(5 : ℤ_[5])} := by
    rw [←heq,Ideal.span_singleton_mul_right_unit hunit]
  refine ⟨i,hi,hg,?_,?_,hunit,hid,by simpa [sub_eq_add_neg] using hunit,by simpa using hid⟩
  · change g (-i) = 18; rw [map_neg,hg]; decide
  · intro j; rw [←hi,sq_eq_sq_iff_eq_or_eq_neg]

end PadicInt
