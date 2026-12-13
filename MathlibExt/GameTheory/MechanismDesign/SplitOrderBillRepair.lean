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

/-! # Repairing posted bills against order splitting -/

@[expose] public section
namespace MathlibExt.GameTheory.SplitOrderBillRepair

/-- **Bill for the parts of one split order.** At a schedule of nonnegative whole-cent
prices $f$, pay the sum of the posted quotes for the sizes in a finite list. Parts may
repeat; their sizes add to the delivered order. The empty list delivers zero, and a
zero-size part is harmless when its price is zero. No disposal or overdelivery is used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
alternatives. Repeated packs and the delivery constraint are specified here. -/
def bill (f : ℕ → ℕ) (parts : List ℕ) := (parts.map f).sum

/-- **Every split places a sharp constraint on the size of a uniform bill repair.**
Take any nonnegative whole-cent posted menu, including its quote at zero. A repair may move
every quote in either direction by at most $e$ cents, makes zero free, and must make
buying two parts separately no cheaper than their combined quote. Such a repair exists
exactly when, for every finite split into $s$ parts, the original combined quote is
at most their original bill plus $(s+1)e$. When this holds there is a pointwise largest
repair: its quote at any size is the cheapest exact split after raising each original
part quote by $e$. The cheapest split exists even for an unbounded menu. Thus testing
one two-part saving at a time against its tolerance need not give the full repair test.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses comparisons of
available choices. The adjustment criterion and greatest repair are derived here. -/
theorem repair (f : ℕ → ℕ) (e : ℕ) :
    let legal := fun q : ℕ → ℕ => q 0=0 ∧ (∀ k, q k≤f k + e ∧ f k≤q k + e) ∧
      ∀ i j, q (i + j)≤q i + q j
    let condition := ∀ L : List ℕ, f L.sum≤bill f L + (L.length + 1) * e
    ((∃ q, legal q) ↔ condition) ∧ (condition → ∃ q, legal q ∧ (∀ g, legal g → ∀ k, g k≤q k) ∧
      ∀ k, IsLeast {v : ℕ | ∃ L : List ℕ, L.sum=k ∧ bill (fun i => f i + e) L=v} (q k)) := by
  classical
  intro legal cond; let u := fun k => f k + e
  have add (L : List ℕ) : bill u L=bill f L + L.length * e := by
    induction L with
    | nil => simp [bill]
    | cons a s ih => change f a + e + bill u s=f a + bill f s + (s.length + 1) * e
                     rw [ih]; ring
  have lower q (h : legal q) (L : List ℕ) : q L.sum≤bill u L := by
    induction L with
    | nil => change q 0≤0; rw [h.1]
    | cons i s ih => exact (h.2.2 i s.sum).trans (Nat.add_le_add (h.2.1 i).1 ih)
  have existsBill k : ∃ v,∃ L : List ℕ, L.sum=k ∧ bill u L=v := ⟨u k,[k], by simp, by simp [bill]⟩
  let q := fun k => Nat.find (existsBill k)
  have rep k : ∃ L : List ℕ, L.sum=k ∧ bill u L=q k := Nat.find_spec (existsBill k)
  have cheap (L : List ℕ) : q L.sum≤bill u L := Nat.find_min' (existsBill _) ⟨L, rfl, rfl⟩
  have best (h : cond) : legal q := by
    refine ⟨Nat.eq_zero_of_le_zero (cheap []), ?_, ?_⟩
    · intro k; obtain ⟨L, rfl, val⟩ := rep k; refine ⟨?_, ?_⟩
      · simpa [bill, u] using cheap [L.sum]
      · have he := h L; rw [← val, add]; nlinarith only [he]
    · intro i j; obtain ⟨L, rfl, l⟩ := rep i; obtain ⟨M, rfl, m⟩ := rep j
      rw [← l,← m]; simpa [bill] using cheap (L++M)
  have greatest g (hg : legal g) k : g k≤q k := by
    obtain ⟨L, rfl, l⟩ := rep k; rw [← l]; exact lower g hg L
  constructor
  · constructor
    · rintro ⟨g, hg⟩ L; have z := lower g hg L; rw [add] at z
      have z' := (hg.2.1 L.sum).2; nlinarith only [z, z']
    · exact fun h => ⟨q, best h⟩
  · intro h; refine ⟨q, best h, greatest, ?_⟩; intro k; refine ⟨rep k, ?_⟩
    rintro v ⟨L, rfl, rfl⟩; exact cheap L

end MathlibExt.GameTheory.SplitOrderBillRepair
