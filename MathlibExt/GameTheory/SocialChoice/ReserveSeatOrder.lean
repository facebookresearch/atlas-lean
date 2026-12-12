/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # Open-first versus reserve-first priority processing -/

@[expose] public section
namespace MathlibExt.GameTheory.ReserveSeatOrder
open Finset

/-- **Open-stage prefix after reserving protected seats first.** In a common strict
priority ordering let $P(j)$ count protected applicants among the first $j$ names. If
$r$ seats have already gone to the first $r$ protected applicants, then exactly
$j-\min(r,P(j))$ names in that prefix remain available for the open stage. This is a
nonnegative difference. Filling the open seats never skips an available name.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns collective
selection. The reserve-first open-stage prefix count is defined here. -/
def available (P : ℕ → ℕ) (r j : ℕ) := j - min r (P j)

/-- **Exactly which protected ranks are gained by processing open seats first.** Suppose
$P(0)=0$, successive prefix counts rise by zero or one, and there are $m$ open seats,
$r$ reserved seats and $N≥m+r$ applicants. Assume at least $r$ protected names remain
after the first $m$ positions. With open seats first, protected ranks start at zero and
run up to but not including $A=P(m)+r$. With reserved seats first, the open stage ends
at the earliest prefix with $m$ remaining names; the total protected count is
$B=\max(r,P(m+r))$. Consequently $A≥B$, and exactly $\min(P(m),r-[P(m+r)-P(m)])$
protected applicants gain places, displacing equally many ordinary applicants. All
natural differences denote positive parts. There is no displacement precisely if the
first open prefix has no protected applicant or all of the next $r$ names are protected.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes selection
from reports. The priority-reserve comparison using prefix counts is proved here. -/
theorem displacement (P : ℕ → ℕ) (start : P 0 = 0)
    (step : ∀ j, P j ≤ P (j + 1) ∧ P (j + 1) ≤ P j + 1) (m r N : ℕ) (places : m + r ≤ N)
    (supply : P m + r ≤ P N) :
    let f := available P r; let A := P m + r; let B := max r (P (m + r))
    ∃ j, j ≤ N ∧ IsLeast {i | m ≤ f i} j ∧ f j=m ∧ r + (P j - r)=B ∧ B ≤ A ∧ A ≤ P N ∧
      let gained := (range A \ range B).card
      let lost := (range (m + r - B) \ range (m + r - A)).card
      gained=min (P m) (r - (P (m + r) - P m)) ∧ gained=lost ∧
        (gained=0 ↔ P m=0 ∨ P (m + r) - P m=r) := by
  intro f A B
  have walk i z (le : i ≤ z) : P i ≤ P z ∧ P z ≤ P i + (z - i) := by
    induction z, le using Nat.le_induction with
    | base => simp
    | succ z iz ih => have t := step z; omega
  have count j : P j ≤ j := by have z := (walk 0 j (Nat.zero_le _)).2; omega
  have exist : ∃ i, m ≤ f i := ⟨m + r, by dsimp [f, available]; omega⟩
  let j := Nat.find exist; have high : m ≤ f j := Nat.find_spec exist
  have least i (h : m ≤ f i) : j ≤ i := Nat.find_min' exist h
  have endJ : j ≤ m + r := least _ (by dsimp [f, available]; omega)
  have exactJ : f j=m := by
    by_cases z : j=0
    · rw [z] at high ⊢; simp [f, available, start] at high ⊢; omega
    · have no : f (j - 1) < m := by by_contra! h; have t := least (j - 1) h; omega
      have st := step (j - 1); rw [show j - 1 + 1=j by omega] at st
      dsimp [f, available] at no high ⊢; omega
  have diff := walk j (m + r) endJ; have cm := count m; have cj := count j
  have bound : r + (P j - r)=B := by dsimp [f, available] at exactJ; dsimp [B]; omega
  have movement := walk m (m + r) (by omega)
  have le : B ≤ A := by dsimp [B, A]; omega
  have rem : A ≤ m + r := by dsimp [A]; omega
  refine ⟨j, endJ.trans places,⟨high, fun i h => least _ h⟩, exactJ, bound, le, supply, ?_⟩
  intro gained lost
  have ga : gained=A - B := by
    dsimp [gained]; rw [card_sdiff_of_subset (range_mono le), card_range, card_range]
  have ls : lost=(m + r - B) - (m + r - A) := by
    dsimp [lost]
    rw [card_sdiff_of_subset (range_mono (by omega : m + r - A ≤ m + r - B)),
      card_range, card_range]
  dsimp [A, B] at *; omega

end MathlibExt.GameTheory.ReserveSeatOrder
