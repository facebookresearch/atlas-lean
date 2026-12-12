/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Completing a Nim position by two bounded heaps -/

@[expose] public section
namespace MathlibExt.GameTheory.BoundedNimCompletions

open Finset

/-- **Number of losing two-heap completions.** Two ordered unobserved heaps have sizes
in $\{0,\ldots,N-1\}$. If the known heaps have nim-sum $s$, choosing the first unknown
size $x$ forces the second size to be $x\mathbin{\mathrm{xor}}s$ for a losing position.
Count the first choices for which both sizes respect the cap. Heaps of size zero and pairs
of equal size are permitted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 1.1.12, p. 17, characterizes losing Nim
positions by zero nim-sum. The equal-cap ordered completion count is defined here. -/
def count (s N : ℕ) := ((range N).filter fun x => x ^^^ s<N).card

private def upper (H N : ℕ) := ((range N).filter fun x => x / H % 2=1).card

private theorem flip (q : ℕ) : q ^^^ 1 = if q % 2=0 then q + 1 else q - 1 := by
  have hi := Nat.xor_div_two (a := q) (b := 1)
  have bit := Nat.xor_mod_two_eq_one (a := q) (b := 1)
  simp only [Nat.reduceDiv, Nat.xor_zero] at hi
  have par : ((q ^^^ 1) % 2=1) ↔ ¬q % 2=1 := by simpa only [Nat.reduceMod, iff_true] using bit
  split_ifs <;> omega

private theorem tail (H b r : ℕ) (h : 0 < H) (cap : r ≤ 2 * H) :
    upper H (2 * b * H + r) = upper H (2 * b * H) + (r - H) := by
  have local' (i) (hi : i<r) : (2 * b * H + i) / H % 2=1 ↔ H ≤ i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h]
    have small : i / H<2 := (Nat.div_lt_iff_lt_mul h).2 (by omega)
    have bound : 1 ≤ i / H ↔ H ≤ i := by rw [Nat.le_div_iff_mul_le h, one_mul]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]; omega
  dsimp [upper]; rw [card_filter, card_filter, sum_range_add]
  congr 1
  calc _ = ∑ i ∈ range r, if H ≤ i then 1 else 0 := by
          apply sum_congr rfl; intro i hi; simp only [local' i (mem_range.mp hi)]
       _ = (Ico H r).card := by
          rw [← card_filter]; congr 1; ext i; simp [and_comm]
       _ = _ := Nat.card_Ico _ _

private theorem whole (H b : ℕ) (h : 0 < H) : upper H (2 * b * H)=b * H := by
  induction b with
  | zero => simp [upper]
  | succ b ih =>
    have e := tail H b (2 * H) h le_rfl
    calc upper H (2 * (b + 1) * H) = upper H (2 * b * H + 2 * H) := by congr 1; ring
         _ = upper H (2 * b * H) + (2 * H - H) := e
         _ = (b + 1) * H := by rw [ih, show 2 * H - H=H by omega]; ring

/-- **Closed form for bounded Nim completions.** If the known nim-sum is zero, all $N$
choices for the first heap work. Otherwise take $H=2^k$ with $H≤s<2H$ and write the cap
as $N=2bH+r$ with $0≤r<2H$. The exact number of ordered losing completions is
$2bH+2\max(0,r-H)$. In particular all known nim-sums with the same highest set bit have
identical counts, even though their admissible pairs can be different.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 1.1.12, p. 17, gives the nim-sum test.
The count of bounded pairs and its dependence on the highest bit are proved here. -/
theorem formula (k s b r : ℕ) : let H := 2 ^ k; let N := 2 * b * H + r
    H ≤ s → s<2 * H → r<2 * H → count 0 N=N ∧ count s N=2 * b * H + 2 * (r - H) := by
  intro H N lo hi rem
  have h : 0 < H := by dsimp [H]; positivity
  have quot : s / H=1 := by
    have l := (Nat.le_div_iff_mul_le h).2 (by simpa using lo : 1 * H ≤ s)
    have u := (Nat.div_lt_iff_lt_mul h).2 hi; omega
  let f := fun x : ℕ => x ^^^ s
  have inv x : f (f x)=x := by simp [f, Nat.xor_assoc]
  have qf x : f x / H = if x / H % 2=0 then x / H + 1 else x / H - 1 := by
    dsimp only [f, H]; rw [Nat.xor_div_two_pow, quot, flip]
  have alt x : (f x / H % 2=1) ↔ x / H % 2=0 := by rw [qf]; split_ifs <;> omega
  have down x (u : x / H % 2=1) : f x<x := by
    have a := qf x; rw [ite_eq_right (by omega)] at a
    have l : f x / H<x / H := by
      rw [a]; apply Nat.sub_lt _ Nat.zero_lt_one; by_contra! z; simp [Nat.eq_zero_of_le_zero z] at u
    exact lt_of_not_ge fun ge => (not_le_of_gt l) (Nat.div_le_div_right ge)
  let P := (range N).filter fun x => f x<N
  let B := (range N).filter fun x => x / H % 2=1
  let A := P.filter fun x => x / H % 2=0
  have part : (P.filter fun x => ¬x / H % 2=0)=B := by
    ext x; simp only [P, B, mem_filter, mem_range]; constructor
    · rintro ⟨⟨lt, _⟩, e⟩; exact ⟨lt, by omega⟩
    · rintro ⟨lt, u⟩; exact ⟨⟨lt, (down x u).trans lt⟩, by omega⟩
  have card : A.card=B.card := by
    apply card_bij' (fun x _ => f x) (fun x _ => f x)
    · intro x hx; obtain ⟨⟨_, lt⟩, low⟩ := by simpa only [A, P, mem_filter, mem_range] using hx
      exact mem_filter.mpr ⟨mem_range.mpr lt, (alt _).2 low⟩
    · intro x hx; obtain ⟨lt, u⟩ := by simpa only [B, mem_filter, mem_range] using hx
      have rev := alt (f x); rw [inv] at rev
      simp only [A, P, mem_filter, mem_range, inv]; exact ⟨⟨(down x u).trans lt, lt⟩, rev.mp u⟩
    · intro x _; exact inv x
    · intro x _; exact inv x
  have splits := card_filter_add_card_filter_not (s := P) (fun x => x / H % 2=0)
  change A.card + _=P.card at splits; rw [part, card] at splits
  have cn : B.card=b * H + (r - H) := (tail H b r h rem.le).trans (by rw [whole H b h])
  constructor
  · dsimp [count]; simp only [Nat.xor_zero]
    rw [filter_true_of_mem (fun _ hj => mem_range.mp hj), card_range]
  · change P.card=_; rw [← splits, cn]; ring

end MathlibExt.GameTheory.BoundedNimCompletions
