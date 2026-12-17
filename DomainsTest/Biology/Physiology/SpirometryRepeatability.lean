/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.SpirometryRepeatability
import Mathlib.Tactic.NormNum

/-!
# Tests for the spirometry repeatability criterion

Two equal readings meet the criterion; a single reading does not; for a subject aged 6 or
younger a largest reading of 1.80 L gives a tolerance of 0.18 L, so readings 1.80 and 1.63 L meet
the criterion at age 5 but not at age 30, where the tolerance is 0.150 L; and the gap 0.150 L
itself meets it at age 30.
-/

namespace DomainsTest.Biology.Physiology.SpirometryRepeatability

open MathlibExt.Biology.Physiology.Spirometry

example : MeetsRepeatability {3.1, 3.1} 30 :=
  ⟨3.1, 3.1, 0, rfl, le_rfl, by simp, by norm_num⟩

example (x age : ℝ) : ¬ MeetsRepeatability {x} age := by
  rintro ⟨x₁, x₂, rest, h, -⟩
  have := congrArg Multiset.card h
  simp at this

example : MeetsRepeatability {1.80, 1.63} 5 :=
  ⟨1.80, 1.63, 0, rfl, by norm_num, by simp, by norm_num⟩

example : ¬ MeetsRepeatability {1.80, 1.63} 30 := by
  rintro ⟨x₁, x₂, rest, h, h21, -, hgap⟩
  have hc := congrArg Multiset.card h
  obtain rfl : rest = 0 := by simpa using hc
  have hx₁ : x₁ ∈ ({1.80, 1.63} : Multiset ℝ) := h ▸ Multiset.mem_cons_self _ _
  have hx₂ : x₂ ∈ ({1.80, 1.63} : Multiset ℝ) :=
    h ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  have ha : (1.80 : ℝ) ∈ x₁ ::ₘ x₂ ::ₘ 0 := h ▸ by simp
  have hb : (1.63 : ℝ) ∈ x₁ ::ₘ x₂ ::ₘ 0 := h ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
    Multiset.notMem_zero, or_false] at hx₁ hx₂ ha hb
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
  · norm_num at hb
  · norm_num at hgap
  · norm_num at h21
  · norm_num at ha

example : MeetsRepeatability {3.150, 3.000} 30 :=
  ⟨3.150, 3.000, 0, rfl, by norm_num, by simp, by norm_num⟩

end DomainsTest.Biology.Physiology.SpirometryRepeatability
