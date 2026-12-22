/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome
public import CSLibExt.Algorithms.Lean.DynamicProgramming.LongestCommonSubsequence
public import Mathlib.Order.Bounds.Defs

/-!
# When is an ordinary LCS also a longest common palindrome?

An ordinary LCS supplies a length upper bound, but generally neither its word nor its
length solves the palindrome problem. Equality of the two optimum lengths requires
*some* ordinary maximizing word to be palindromic, not necessarily the witness chosen
by an ordinary LCS implementation with a particular tie rule.
-/

public section
namespace Cslib.Algorithms.Lean.CommonPalindrome
open List
variable {α : Type*} [DecidableEq α]

/-- **The existing ordinary LCS optimum bounds the palindrome-constrained length.**
Both sides refer to the actual algorithms' outputs, rather than independent abstract
extremal functions.

Source: `longestCommonSubsequence_correct` and `solve_spec`. -/
theorem length_le_lcs (x y : List α) :
    (solve x y).1.length ≤ (longestCommonSubsequence x y).ret.1 := by
  obtain ⟨_,hx,hy,_⟩ := solve_spec x y
  obtain ⟨len,_,_,best⟩ := longestCommonSubsequence_correct x y
  exact (best _ hx hy).trans_eq len

/-- **Equality with ordinary LCS length iff a longest common sublist is palindromic.**
This is an existence condition on ordinary optimal words and does not inspect just one
arbitrarily selected LCS.

Source: exact tightness characterization proved here. -/
theorem length_eq_lcs_iff (x y : List α) :
    (solve x y).1.length = (longestCommonSubsequence x y).ret.1 ↔
    ∃ u : List α, u.Palindrome ∧ u <+ x ∧ u <+ y ∧
      u.length = (longestCommonSubsequence x y).ret.1 := by
  obtain ⟨pal,hx,hy,opt⟩ := solve_spec x y; constructor
  · exact fun h => ⟨_,pal,hx,hy,h⟩
  · rintro ⟨u,p,a,b,len⟩; exact le_antisymm (length_le_lcs x y) (len ▸ opt u p a b)

/-- **Least total deletion count for retaining one common palindrome.** The total
number of positions removed from the two original words is minimized by retaining a
longest common palindrome. This counts deletions, not insertions or substring edits.

Source: deletion-count consequence of the LCPS optimum proved here. -/
theorem least_deletions (x y : List α) : let w := (solve x y).1
    IsLeast {d | ∃ u : List α, u.Palindrome ∧ u <+ x ∧ u <+ y ∧
      d = (x.length-u.length)+(y.length-u.length)}
      ((x.length-w.length)+(y.length-w.length)) := by
  obtain ⟨p,a,b,best⟩ := solve_spec x y
  refine ⟨⟨_,p,a,b,rfl⟩,?_⟩; rintro _ ⟨u,h,ux,uy,rfl⟩
  have le := best u h ux uy; omega

end Cslib.Algorithms.Lean.CommonPalindrome
