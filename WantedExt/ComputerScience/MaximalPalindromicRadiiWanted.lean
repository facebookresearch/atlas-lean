/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.StringMatching.MaximalPalindromicRadiiTernary

@[expose] public section

namespace Cslib.Algorithms.Lean.StringMatching

/-- **Maximal palindromic radii at all centers.** A word of length `n` over any alphabet
has `2 * n + 1` centers: even centers are gaps before position `c / 2`, and odd centers
are letters at position `(c - 1) / 2`. The in-bounds factor of radius `k` has endpoints
`c / 2 - k` and `(c + 1) / 2 + k`, and length `2 * k + c % 2`. At every center the
maximal palindromic radius is the greatest admissible radius. Every palindromic occurrence
is recovered at its center with radius at most this maximum. A center maximizing
`2 * maximalPalindromicRadius w c + c.val % 2` exists, and every such center yields a
longest palindromic factor, including for the empty word. No finite-alphabet or decidable
equality assumption is needed.

Sources: A. Apostolico, D. Breslauer and Z. Galil, "Parallel Detection of All Palindromes
in a String", *Theoretical Computer Science* 141(1–2), 163–173 (1995);
G. Manacher, "A New Linear-Time On-Line Algorithm for Finding the Smallest Initial
Palindrome of a String", *Journal of the ACM* 22(3), 346–351 (1975). -/
public theorem_wanted maximal_palindromic_radii :
    (∀ {α : Type*} (w : List α),
      (∀ c : Fin (2 * w.length + 1),
        IsGreatest {k | k ≤ c.val / 2 ∧ (c.val + 1) / 2 + k ≤ w.length ∧
          ((w.drop (c.val / 2 - k)).take (2 * k + c.val % 2)).Palindrome}
          (maximalPalindromicRadius w c)) ∧
      (∀ (c : Fin (2 * w.length + 1)) (k : ℕ),
        k ≤ c.val / 2 → (c.val + 1) / 2 + k ≤ w.length →
        ((w.drop (c.val / 2 - k)).take (2 * k + c.val % 2)).length =
          2 * k + c.val % 2) ∧
      (∀ (l r : ℕ), l ≤ r → r ≤ w.length → ((w.drop l).take (r - l)).Palindrome →
        ∃ c : Fin (2 * w.length + 1),
          let k := (r - l) / 2
          c.val = l + r ∧ k ≤ maximalPalindromicRadius w c ∧
            c.val / 2 - k = l ∧ (c.val + 1) / 2 + k = r ∧
            (w.drop (c.val / 2 - k)).take (2 * k + c.val % 2) =
              (w.drop l).take (r - l)) ∧
      (∃ c : Fin (2 * w.length + 1),
        ∀ d : Fin (2 * w.length + 1),
          2 * maximalPalindromicRadius w d + d.val % 2 ≤
            2 * maximalPalindromicRadius w c + c.val % 2) ∧
      (∀ c : Fin (2 * w.length + 1),
        (∀ d : Fin (2 * w.length + 1),
          2 * maximalPalindromicRadius w d + d.val % 2 ≤
            2 * maximalPalindromicRadius w c + c.val % 2) →
        let k := maximalPalindromicRadius w c
        let p := (w.drop (c.val / 2 - k)).take (2 * k + c.val % 2)
        p.Palindrome ∧ p.IsInfix w ∧ p.length = 2 * k + c.val % 2 ∧
          ∀ u : List α, u.IsInfix w → u.Palindrome → u.length ≤ p.length))

end Cslib.Algorithms.Lean.StringMatching
