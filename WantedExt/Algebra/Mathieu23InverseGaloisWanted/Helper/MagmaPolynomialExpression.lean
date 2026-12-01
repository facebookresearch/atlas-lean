/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Algebra.Mathieu23InverseGaloisWanted
import Aesop

/-!
# Support for the Mathieu M23 polynomial output syntax
-/

@[expose] public section

namespace MathlibExt.Algebra.Mathieu23InverseGaloisWanted

namespace MagmaPolynomialExpression

/-- Every integer polynomial has an expression in the permitted output syntax. -/
theorem exists_eval (p : Polynomial ℤ) : ∃ e : MagmaPolynomialExpression, e.eval = p := by
  induction p using Polynomial.induction_on with
  | C z => exact ⟨integer z, rfl⟩
  | add p q hp hq =>
    obtain ⟨e, he⟩ := hp
    obtain ⟨f, hf⟩ := hq
    exact ⟨add e f, by simp only [eval, he, hf]⟩
  | monomial n z h =>
    obtain ⟨e, he⟩ := h
    exact ⟨mul e indeterminate, by simp only [eval, he, pow_succ, mul_assoc]⟩

/-- Rendered output contains only decimal digits and the permitted polynomial punctuation. -/
theorem render_characters (e : MagmaPolynomialExpression) (c : Char)
    (hc : c ∈ e.render.toList) :
    c.isDigit = true ∨ c ∈ ['x', '+', '-', '*', '^', '(', ')'] := by
  have hn (n : ℕ) (c : Char) (h : c ∈ n.repr.toList) : c.isDigit = true := by
    apply Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide)
    simpa only [Nat.toList_repr] using h
  have hz (z : ℤ) (c : Char) (h : c ∈ (toString z).toList) :
      c.isDigit = true ∨ c = '-' := by
    rw [Int.toString_eq_repr, Int.repr_eq_ite] at h
    split_ifs at h
    · exact Or.inl (hn _ _ h)
    · simp only [String.toList_append, List.mem_append] at h
      rcases h with h | h
      · exact Or.inr (by simpa using h)
      · exact Or.inl (hn _ _ h)
  induction e
  case integer z =>
    simp only [render, String.toList_append, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · aesop
    · rcases hz z c hc with hd | hm
      · exact Or.inl hd
      · subst c
        exact Or.inr (by decide)
    · aesop
  all_goals
    simp only [render, String.toList_append, List.mem_append, Nat.toString_eq_repr] at hc
    aesop

end MagmaPolynomialExpression

end MathlibExt.Algebra.Mathieu23InverseGaloisWanted
