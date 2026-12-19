/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Table

/-!
# A longest common palindromic subsequence with both embeddings

Return the word and the paired increasing positions at which it occurs in the original
two inputs. Different maximum-length palindromes or different occurrences of one word
can tie: this solver promises an attaining witness, not a unique spelling or alignment.
-/

public section
namespace Cslib.Algorithms.Lean.CommonPalindrome
open List
variable {α : Type*} [DecidableEq α]

/-- **Solve for an attaining common palindromic subsequence.** The first component is
the word and the second gives the two bounded original positions of each letter. The
empty palindrome is always available, including when the alphabet has no common letter.

Source: matched-pair nesting in S. R. Chowdhury, M. M. Hasan, S. Iqbal and M. S. Rahman,
*Computing a Longest Common Palindromic Subsequence*, §4.1, p. 6,
https://arxiv.org/abs/1110.5296v1; table and paired certificates developed here. -/
@[expose] def solve (x y : List α) : List α × List (Pos x.length y.length) :=
  let c := query x y none; (spell x c,c)

/-- **Both positional readings are exact and strictly increasing.** This verifies the
actual witness returned by the solver, not solely the existence of some embeddings.

Source: paired-grid reconstruction proved here. -/
theorem solve_positions (x y : List α) :
    let (w,c) := solve x y
    (c.map Prod.fst).Pairwise (· < ·) ∧ (c.map Prod.snd).Pairwise (· < ·) ∧
    (c.map Prod.fst).map x.get = w ∧ (c.map Prod.snd).map y.get = w := by
  let c := query x y none; obtain ⟨matchAt,order,_⟩ := (query_spec x y none).1
  change (c.map Prod.fst).Pairwise _ ∧ (c.map Prod.snd).Pairwise _ ∧ _ ∧ _
  refine ⟨List.pairwise_map.mpr (order.imp fun h => h.1),
    List.pairwise_map.mpr (order.imp fun h => h.2),?_,?_⟩
  · simp [spell,List.map_map,Function.comp_def]
  · simp only [spell,List.map_map,Function.comp_def]
    exact List.map_congr_left fun p m => (matchAt p m).2.symm

/-- **The word is a palindrome and a longest one among common sublists.** Optimality
quantifies over every word with both sublist embeddings and Mathlib's `Palindrome`
property, even if that word has many different embeddings in each input.

Source: global optimality proved here for the LCPS objective of Chowdhury et al., §1. -/
theorem solve_spec (x y : List α) :
    let w := (solve x y).1
    w.Palindrome ∧ w <+ x ∧ w <+ y ∧ ∀ u, u.Palindrome → u <+ x → u <+ y → u.length ≤ w.length := by
  obtain ⟨ok,maximal⟩ := query_spec x y none
  obtain ⟨pal,hx,hy⟩ := (good_iff_word ..).mpr ⟨_,ok,rfl⟩
  refine ⟨pal,hx,hy,?_⟩; intro u pu ux uy
  obtain ⟨c,good,rfl⟩ := (good_iff_word ..).mp ⟨pu,ux,uy⟩
  simpa [spell,solve] using maximal c good

/-- **Exact length-threshold decision.** A common palindrome of length at least `k`
exists iff the returned word is long enough. No assumption that a particular ordinary
longest common subsequence is palindromic enters either direction.

Source: decision form of the LCPS optimum proved here. -/
theorem threshold_iff (x y : List α) (k : ℕ) : k ≤ (solve x y).1.length ↔
    ∃ w, w.Palindrome ∧ w <+ x ∧ w <+ y ∧ k ≤ w.length := by
  obtain ⟨pal,hx,hy,upper⟩ := solve_spec x y; constructor
  · exact fun h => ⟨_,pal,hx,hy,h⟩
  · rintro ⟨w,p,a,b,l⟩; exact l.trans (upper w p a b)

end Cslib.Algorithms.Lean.CommonPalindrome
