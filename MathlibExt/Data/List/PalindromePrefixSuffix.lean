/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix
import Mathlib.Algebra.Order.Group.Nat

/-!
# Long palindromic borders force palindromes

If a palindrome `p` is both a prefix and a suffix of a list `u` and `|u| < 2 |p|`, then `u` is
itself a palindrome: the prefix and suffix copies of `p` overlap, and reflecting through each of
them identifies `u` with its reverse.

## Main results

* `List.reverse_eq_self_of_isPrefix_of_isSuffix_of_palindrome`
-/

@[expose] public section

namespace List

/-- If `p = p.reverse`, `p <+: u`, `p <:+ u` and `u.length < 2 * p.length`, then
`u = u.reverse`. -/
theorem reverse_eq_self_of_isPrefix_of_isSuffix_of_palindrome {α : Type*} (u p : List α)
    (hp : p = p.reverse)
    (hpre : p <+: u)
    (hsuf : p <:+ u)
    (hlen : u.length < 2 * p.length) :
    u = u.reverse := by
  obtain ⟨s, hs⟩ := hpre
  obtain ⟨t, ht⟩ := hsuf
  have hlu : u.length = p.length + s.length := by
    rw [← hs, List.length_append]
  have hlu2 : u.length = t.length + p.length := by
    rw [← ht, List.length_append]
  have hts : t.length = s.length := by omega
  have hsltp : s.length < p.length := by omega
  have hurev : u.reverse = p ++ t.reverse := by
    rw [← ht, List.reverse_append, ← hp]
  suffices h : s = t.reverse by
    calc u = p ++ s := hs.symm
      _ = p ++ t.reverse := by rw [h]
      _ = u.reverse := hurev.symm
  have hps : p ++ s = t ++ p := by rw [hs, ht]
  apply List.ext_getElem
  · simp [hts]
  · intro i hi1 hi2
    have hi_lt_t : i < t.length := by simp at hi2; omega
    simp only [List.getElem_reverse]
    have key1 : s[i] = (p[p.length + i - t.length]'(by omega)) := by
      have h1 : (p ++ s)[p.length + i]'(by simp; omega) =
          (t ++ p)[p.length + i]'(by simp; omega) := by
        simp [hps]
      simp only [List.getElem_append] at h1
      split at h1
      · omega
      · split at h1
        · omega
        · convert h1 using 2; omega
    have key2 : (t[t.length - 1 - i]'(by omega)) = (p[t.length - 1 - i]'(by omega)) := by
      have h2 : (p ++ s)[t.length - 1 - i]'(by simp; omega) =
          (t ++ p)[t.length - 1 - i]'(by simp; omega) := by
        simp [hps]
      simp only [List.getElem_append] at h2
      split at h2
      · split at h2
        · exact h2.symm
        · omega
      · omega
    have key3 : (p[p.length + i - t.length]'(by omega)) = (p[t.length - 1 - i]'(by omega)) := by
      have bound : p.length + i - t.length < p.reverse.length := by simp; omega
      have step2 : (p[p.length + i - t.length]'(by omega)) =
          (p.reverse[p.length + i - t.length]'bound) := by
        congr 1
      rw [step2]
      simp only [List.getElem_reverse]
      congr 1
      omega
    rw [key1, key3, key2]

end List
