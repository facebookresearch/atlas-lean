/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-!
# One-sided leaf promotions for a greedy path

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, greedy conditional expectations, p. 59. Vadhan selects a child with maximal conditional
success. The coherent minimum number of Boolean leaf promotions is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.GreedyPathLeafPromotions

/-- **Feasible repaired totals along a target path of a fair binary tree.** The leaf
has its initial good count $b$ out of one. A nonempty list starts at the outermost fork
with its initial number of good sibling leaves. Both halves have as many leaves as
the inner subtree. Good leaves may be kept or added, and the target half must finish
with at least the sibling count, so it can be chosen on a tie.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, greedy conditional expectations, p. 59. Vadhan maximizes the conditional success count on
branches. The one-sided leaf-edit model is defined here. -/
def reachable (b : ℕ) : List ℕ → ℕ → Prop
  | [], k => b≤k ∧ k≤1
  | a::s, k => ∃ x y, reachable b s x ∧ a≤y ∧ y≤2^s.length ∧ y≤x ∧ x+y=k

/-- **Largest initial sibling advantage along the designated path.** Compare the
sibling count to the original good leaves in the opposite child. Record the largest
positive excess over all levels, using zero when the list of comparisons is empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, greedy conditional expectations, p. 59. Vadhan uses conditional success to choose bits. The
largest original deficit for this repair problem is defined here. -/
def deficit (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::s => max (a-(b+s.sum)) (deficit b s)

/-- **A single maximum deficit gives the sharp coherent leaf-promotion bill.** Let
the target leaf initially have zero or one success, and let every sibling count fit its
subtree capacity. The minimum number of actual bad-to-good leaf edits making all the
path decisions greedy is the maximum original sibling advantage. Counts anywhere
from this minimum up to promotion of every bad leaf are feasible; the budget refers
to distinct leaf changes, not a sum of errors charged separately at different forks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, greedy conditional expectations, p. 59. Vadhan chooses a child by conditional expectation.
The coherent promotion spectrum is proved here. -/
theorem budget (b : ℕ) (path : List ℕ) (leaf : b ≤ 1)
    (valid : ∀ a s, (a :: s).IsSuffix path → a ≤ 2 ^ s.length) :
    (∀ k,reachable b path (b+path.sum+k) ↔ deficit b path≤k ∧ b+path.sum+k≤2^path.length) ∧
      IsLeast {k : ℕ | reachable b path (b+path.sum+k)} (deficit b path) := by
  have span (s : List ℕ) (ok : ∀ a t,(a::t).IsSuffix s → a≤2^t.length) :
      b+s.sum+deficit b s≤2^s.length ∧
      ∀ k,reachable b s k ↔ b+s.sum+deficit b s≤k ∧ k≤2^s.length := by
    induction s with
    | nil =>
      simpa [reachable,deficit] using
        (show b≤1 ∧ ∀ k,b≤k ∧ k≤1 ↔ b≤k ∧ k≤1 from ⟨leaf,fun _ ↦ Iff.rfl⟩)
    | cons a s ih =>
      have tail : s.IsSuffix (a::s) := ⟨[a],rfl⟩
      obtain ⟨room,range⟩ := ih (fun a t h ↦ ok _ _ (h.trans tail))
      have ar := ok a s (show (a::s).IsSuffix (a::s) from ⟨[],rfl⟩)
      simp only [List.length_cons,pow_succ,List.sum_cons,deficit]
      constructor
      · omega
      · intro k; constructor
        · rintro ⟨x,y,hx,ay,cy,yx,rfl⟩; obtain ⟨_,_⟩ := (range x).mp hx; omega
        · rintro ⟨need,cap⟩; let x := min (2^s.length) (k-a)
          refine ⟨x,k-x,(range x).mpr ?_,?_,?_,?_,?_⟩ <;> dsimp [x] <;> omega
  obtain ⟨limit,iff⟩ := span path valid
  refine ⟨fun k ↦ (iff _).trans (by omega),?_,?_⟩
  · exact (iff _).mpr ⟨le_rfl,limit⟩
  · intro k hk; obtain ⟨_,_⟩ := (iff _).mp hk; omega

end MathlibExt.Probability.GreedyPathLeafPromotions
