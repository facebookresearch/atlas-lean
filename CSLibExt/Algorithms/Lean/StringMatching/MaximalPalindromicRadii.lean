/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Palindrome
public import MathlibExt.Combinatorics.PalindromicRecurrentOutsideP

/-!
# Maximal palindromic radii at all centers

For a list of length $n$ over any alphabet, the even centers are its $n+1$ gaps and the
odd centers are its $n$ letters. At each center we take the greatest radius of an in-bounds
palindromic factor. Any center maximizing the resulting factor length yields a longest
palindromic factor. This is a specification, not an algorithm with a running-time bound.

## References

- Alberto Apostolico, Dany Breslauer, and Zvi Galil, “Parallel detection of all palindromes in a
  string,” *Theoretical Computer Science* 141(1–2), 163–173 (1995), §1 (even and odd maximal radii),
  DOI 10.1016/0304-3975(94)00083-U. Here both kinds of center use a single zero-based index,
  and radius zero is allowed at every gap, including the terminal gap.
-/

namespace Cslib.Algorithms.Lean.StringMatching

variable {α : Type*}

private noncomputable def radiusCandidates (w : List α) (c : Fin (2 * w.length + 1)) :
    Finset Nat := by
  classical
  exact (Finset.range (c.val / 2 + 1)).filter fun k ↦
    (c.val + 1) / 2 + k ≤ w.length ∧ ((w.drop (c.val / 2 - k)).take (2 * k + c.val % 2)).Palindrome

private theorem mem_radiusCandidates (w : List α) (c : Fin (2 * w.length + 1)) (k : Nat) :
    k ∈ radiusCandidates w c ↔ k ≤ c.val / 2 ∧ (c.val + 1) / 2 + k ≤ w.length ∧
      ((w.drop (c.val / 2 - k)).take (2 * k + c.val % 2)).Palindrome := by
  classical
  simp [radiusCandidates, Nat.lt_succ_iff]

private theorem radiusCandidates_nonempty (w : List α) (c : Fin (2 * w.length + 1)) :
    (radiusCandidates w c).Nonempty := by
  refine ⟨0, (mem_radiusCandidates w c 0).2 ⟨Nat.zero_le _, ?_, ?_⟩⟩
  · have := c.isLt
    omega
  · have h : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases h with h | h
    · simpa [h] using (List.Palindrome.nil : ([] : List α).Palindrome)
    · have hc : c.val / 2 < w.length := by
        have := c.isLt
        omega
      simp only [Nat.sub_zero, Nat.mul_zero, Nat.zero_add, h, List.drop_eq_getElem_cons hc,
        List.take_succ_cons, List.take_zero]
      exact List.Palindrome.singleton _

/-- **Maximal palindromic radius.** For a word $w$ of length $n$ over any alphabet, centers are
$0 \le c \le 2n$. An even $c$ is the gap before index $c/2$ (after the last letter if $c=2n$),
and an odd $c$ is the letter at index $(c-1)/2$. The radius is the largest natural number $k$
for which the half-open factor $w[\lfloor c/2\rfloor-k,\,\lceil c/2\rceil+k)$ lies in $w$
and is a palindrome. Its length is $2k+(c\bmod 2)$. Radius zero is admissible at every center:
it gives the empty factor at a gap and a singleton at a letter, so the empty word has one center
with radius zero. See Apostolico, Breslauer, and Galil, “Parallel detection of all palindromes in a
string,” §1, for the even and odd radii. -/
public noncomputable def maximalPalindromicRadius (w : List α) (c : Fin (2 * w.length + 1)) : Nat :=
  (radiusCandidates w c).max' (radiusCandidates_nonempty w c)

/-- **Characterization of the maximal radius.** The radius at $c$ is admissible and dominates
all admissible $k$: the left endpoint $\lfloor c/2\rfloor-k$ must not underflow, the right
endpoint $\lceil c/2\rceil+k$ must not exceed the word length, and the factor of length
$2k+(c\bmod 2)$ at the left endpoint must be a palindrome. -/
public theorem isGreatest_maximalPalindromicRadius (w : List α) (c : Fin (2 * w.length + 1)) :
    IsGreatest {k | k ≤ c.val / 2 ∧ (c.val + 1) / 2 + k ≤ w.length ∧
      ((w.drop (c.val / 2 - k)).take (2 * k + c.val % 2)).Palindrome}
      (maximalPalindromicRadius w c) := by
  have h := (radiusCandidates w c).isGreatest_max' (radiusCandidates_nonempty w c)
  exact ⟨(mem_radiusCandidates w c _).1 h.1, fun _ hk ↦ h.2 ((mem_radiusCandidates w c _).2 hk)⟩

/-- **Maximal radius for ternary words.** Over $\{0,1,2\}$, the radius is also the greatest
$k$ with $k \le \lfloor c/2\rfloor$ and $\lceil c/2\rceil+k \le |w|$ for which the factor
of length $2k+(c\bmod 2)$ starting at $\lfloor c/2\rfloor-k$ equals its reversal, expressed
using the ternary palindrome predicate. -/
public theorem isGreatest_maximalPalindromicRadius_ternary (w : List (Fin 3))
    (c : Fin (2 * w.length + 1)) :
    IsGreatest {k | k ≤ c.val / 2 ∧ (c.val + 1) / 2 + k ≤ w.length ∧
      MathlibExt.Combinatorics.PalindromicRecurrentOutsidePWanted.IsPalindrome
        ((w.drop (c.val / 2 - k)).take (2 * k + c.val % 2))}
      (maximalPalindromicRadius w c) := by
  simpa only [MathlibExt.Combinatorics.PalindromicRecurrentOutsidePWanted.IsPalindrome,
    List.Palindrome.iff_reverse_eq, eq_comm] using isGreatest_maximalPalindromicRadius w c

/-- **The center of a palindromic factor.** If $l \le r \le |w|$ and $w[l,r)$ is a palindrome,
it has center $c=l+r$ and radius $k=\lfloor(r-l)/2\rfloor$. This radius is at most the
maximal radius at $c$, and the centered endpoints are $l$ and $r$. The interval may be empty. -/
public theorem palindromic_factor_radius (w : List α) {l r : Nat} (hlr : l ≤ r) (hr : r ≤ w.length)
    (hp : ((w.drop l).take (r - l)).Palindrome) :
    ∃ c : Fin (2 * w.length + 1),
      let k := (r - l) / 2
      c.val = l + r ∧ k ≤ maximalPalindromicRadius w c ∧
        c.val / 2 - k = l ∧ (c.val + 1) / 2 + k = r := by
  let c : Fin (2 * w.length + 1) := ⟨l + r, by omega⟩
  let k := (r - l) / 2
  have hleft : c.val / 2 - k = l := by dsimp [c, k]; omega
  have hright : (c.val + 1) / 2 + k = r := by dsimp [c, k]; omega
  have hlen : 2 * k + c.val % 2 = r - l := by dsimp [c, k]; omega
  refine ⟨c, rfl, (isGreatest_maximalPalindromicRadius w c).2 ?_, hleft, hright⟩
  exact ⟨by dsimp [c, k]; omega, by rwa [hright], by rwa [hleft, hlen]⟩

/-- **Recovering a longest palindromic factor.** Let $c$ be any center maximizing
$2\,\mathrm{rad}_w(c)+(c\bmod 2)$ over all centers of $w$. With $k=\mathrm{rad}_w(c)$,
the factor starting at $\lfloor c/2\rfloor-k$ with length $2k+(c\bmod 2)$ is a palindrome,
is an infix of $w$, and is at least as long as every palindromic infix of $w$.
Ties require no particular choice; the empty word yields the empty factor. -/
public theorem longest_palindromic_factor_of_maximal_center (w : List α)
    (c : Fin (2 * w.length + 1))
    (hc : ∀ d : Fin (2 * w.length + 1),
      2 * maximalPalindromicRadius w d + d.val % 2 ≤ 2 * maximalPalindromicRadius w c + c.val % 2) :
    let k := maximalPalindromicRadius w c
    let p := (w.drop (c.val / 2 - k)).take (2 * k + c.val % 2)
    p.Palindrome ∧ p.IsInfix w ∧ p.length = 2 * k + c.val % 2 ∧
      ∀ u : List α, u.IsInfix w → u.Palindrome → u.length ≤ p.length := by
  dsimp only
  let k := maximalPalindromicRadius w c
  let l := c.val / 2 - k
  let m := 2 * k + c.val % 2
  obtain ⟨hleft, hright, hpal⟩ := (isGreatest_maximalPalindromicRadius w c).1
  have hinfix : ((w.drop l).take m).IsInfix w :=
    (List.take_prefix m (w.drop l)).isInfix.trans (List.drop_suffix l w).isInfix
  have hlen : ((w.drop l).take m).length = m := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left]
    dsimp [l, m]
    omega
  refine ⟨hpal, hinfix, hlen, ?_⟩
  intro u hu hpu
  obtain ⟨a, b, hw⟩ := hu
  have hr : a.length + u.length ≤ w.length := by simp [← hw]
  have hslice : (w.drop a.length).take u.length = u := by
    rw [← hw, List.append_assoc, List.drop_left, List.take_left]
  have hlength : a.length + u.length - a.length = u.length := by omega
  obtain ⟨d, hd, hk, _, _⟩ := palindromic_factor_radius w (Nat.le_add_right a.length u.length) hr
    (by rwa [hlength, hslice])
  have hmax := hc d
  rw [hlen]
  dsimp only [m, k]
  omega

end Cslib.Algorithms.Lean.StringMatching
