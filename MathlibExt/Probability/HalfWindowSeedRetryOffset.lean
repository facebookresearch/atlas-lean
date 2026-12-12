/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# A single retry map for all cyclic failure windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, translates of accepting coin strings, pp. 57–58; §2.2.2, one-sided repetitions, p. 19.
Vadhan covers coin strings by translates and repeats one-sided tests. The sharp retry overlap and
uniqueness from all half windows are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.HalfWindowSeedRetryOffset
open Finset

/-- **Clockwise offset on a numbered ring of $2h$ seed positions.** Both arguments
are represented by natural numbers below the ring size. Offset zero includes the first
position in a window, and its right endpoint is excluded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, translates of accepting coin strings, pp. 57–58; §2.2.2, one-sided repetitions, p. 19.
Vadhan translates subsets of coin strings. This oriented cyclic seed convention is defined here.
-/
def offset (h t i : ℕ) := if t ≤ i then i-t else i+2*h-t

/-- **The retry partner halfway around the ring.** Choose the initial seed uniformly,
then retry at the diametrically opposite seed. No new random bit is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, translates of accepting coin strings, pp. 57–58; §2.2.2, one-sided repetitions, p. 19.
Vadhan studies translations of accepting sets. This deterministic pairing of ordered seeds is
defined here. -/
def opposite (h i : ℕ) := if i<h then i+h else i-h

private theorem halfOnly (h i j : ℕ) (ph : 0 < h) (pi : i < 2 * h) (pj : j < 2 * h) :
    (∀ t<2*h,offset h t i<h → h ≤ offset h t j) ↔ j=opposite h i := by
  constructor
  · intro all
    have l := all i pi (by simp [offset,ph])
    let last := if h ≤ i+1 then i+1-h else i+1+h
    have endAt : offset h last i < h := by dsimp [last,offset]; split_ifs <;> omega
    have r := all last (by dsimp [last]; split <;> omega) endAt
    dsimp [opposite,offset,last] at *; split_ifs at * <;> omega
  · rintro rfl t ht m; dsimp [offset,opposite] at *; split_ifs at * <;> omega

/-- **Only antipodal retries avoid every double failure on half windows.** On a
positive even ring take an arbitrary retry map carrying valid slots to valid slots.
Avoiding joint failure for every cyclic failure interval of half the ring is equivalent
to being the antipodal map everywhere on valid slots. In origin-relative coordinates,
for each window width up to the full size the antipodal joint-failure count is twice the
excess of its width over the half size (zero for shorter windows). Every permutation of
the slots incurs at least that many failures on a window of that size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, translates of accepting coin strings, pp. 57–58; §2.2.2, one-sided repetitions, p. 19.
Vadhan covers a finite seed space by translates. The simultaneous half-window rigidity and sharp
cyclic overlap count are proved here. -/
theorem optimal (h : ℕ) (ph : 0 < h) (f : ℕ → ℕ) (valid : ∀ i < 2 * h, f i < 2 * h) :
    ((∀ i<2*h,∀ t<2*h,offset h t i<h → h ≤ offset h t (f i)) ↔ ∀ i<2*h,f i=opposite h i) ∧
      ∀ w ≤ 2*h,((range w).filter (fun i ↦ opposite h i<w)).card=2*(w-h) ∧
        ∀ g : ℕ → ℕ,Set.InjOn g (range (2*h)) → (∀ i<2*h,g i<2*h) →
          2*(w-h) ≤ ((range w).filter (fun i ↦ g i<w)).card := by
  refine ⟨⟨fun a i hi ↦ (halfOnly h i _ ph hi (valid i hi)).mp (a i hi),
    fun a i hi ↦ (halfOnly h i _ ph hi (valid i hi)).mpr (a i hi)⟩,?_⟩
  intro w bound; have eq : (range w).filter (fun i ↦ opposite h i<w)=range (w-h)∪Ico h w := by
    ext i; rw [mem_filter,mem_union,mem_range,mem_range,mem_Ico]
    unfold opposite; split_ifs <;> omega
  refine ⟨?_,?_⟩
  · rw [eq,card_union_of_disjoint]; · simp [Nat.card_Ico]; omega
    apply disjoint_left.mpr; intro i l r; simp only [mem_range,mem_Ico] at l r; omega
  · intro g inj live; let missed := (range w).filter (fun i ↦ ¬g i<w)
    have cap : missed.card ≤ (Ico w (2*h)).card := by
      apply card_le_card_of_injOn g
      · intro i hi; obtain ⟨u,v⟩ := mem_filter.mp hi
        exact mem_Ico.mpr ⟨by omega,live _ (by have := mem_range.mp u; omega)⟩
      · apply inj.mono; intro i hi
        exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hi).1) bound)
    have cnt := card_filter_add_card_filter_not (s := range w) (fun i ↦ g i<w)
    change _+missed.card=_ at cnt; rw [card_range] at cnt; rw [Nat.card_Ico] at cap; omega

end MathlibExt.Probability.HalfWindowSeedRetryOffset
