/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! # Barriers to voluntary adoption on a path -/

@[expose] public section
namespace MathlibExt.GameTheory.LocalAdoptionBarriers

/-- **Reachability by voluntary adoption.** Number locations from zero to $n$.
Both endpoints have adopted, as has every designated seed. A person designated
reluctant may join once both adjacent locations have joined; anyone else needs
either one. Decisions persist. Locations beyond $n$ are treated as active padding;
the left neighbor at index zero is zero itself. Membership means that a finite
sequence of authorized adoptions can activate the location.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares a player's
available actions at fixed choices of the others. The path response rule is specified here. -/
inductive Joined (n : ℕ) (hard seed : ℕ → Prop) : ℕ → Prop
  | first : Joined n hard seed 0
  | last {i} : n ≤ i → Joined n hard seed i
  | start {i} : seed i → Joined n hard seed i
  | both {i} : Joined n hard seed (i - 1) → Joined n hard seed (i + 1) → Joined n hard seed i
  | left {i} : ¬hard i → Joined n hard seed (i - 1) → Joined n hard seed i
  | right {i} : ¬hard i → Joined n hard seed (i + 1) → Joined n hard seed i

/-- **A seedless interval with two reluctant ends explains each failure of adoption.**
For every finite path length $n$, every choice of reluctant locations and subsidized
seeds, and every index $i$, that index cannot be activated exactly when it lies in
a closed interval strictly inside the path whose two distinct endpoints are reluctant
and which contains no seed, endpoints included. Thus a subsidy policy activates
everyone exactly when it hits each interval between distinct reluctant interior
locations. In a two-person interval no amount of support outside that interval
gets either endpoint started.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, states the
unilateral comparison principle. The locationwise barrier characterization is proved here. -/
theorem barriers (n : ℕ) (hard seed : ℕ → Prop) :
    let block := fun l r => 0<l ∧ l<r ∧ r<n ∧ hard l ∧ hard r ∧ ∀ j, l ≤ j → j≤r → ¬seed j
    (∀ i,¬Joined n hard seed i ↔ ∃ l r, block l r ∧ l ≤ i ∧ i ≤ r) ∧
      ((∀ i, Joined n hard seed i) ↔ ∀ l r, 0<l → l<r → r<n → hard l → hard r →
        ∃ j, l ≤ j ∧ j≤r ∧ seed j) := by
  classical
  intro block
  have stop l r (bar : block l r) {i} (on : Joined n hard seed i) : ¬(l ≤ i ∧ i ≤ r) := by
    obtain ⟨lp, lr, rn, hl, hr, free⟩ := bar
    induction on with
    | first => omega
    | last h => omega
    | start s => exact fun ⟨a, b⟩ => free _ a b s
    | @both i _ _ a b => omega
    | @left i soft _ ih => intro ⟨a, b⟩; have ne : i≠l := fun eq => soft (eq ▸ hl); omega
    | @right i soft _ ih => intro ⟨a, b⟩; have ne : i≠r := fun eq => soft (eq ▸ hr); omega
  have which i : ¬Joined n hard seed i ↔ ∃ l r, block l r ∧ l ≤ i ∧ i ≤ r := by
    constructor
    · intro dead; have ip : 0 < i := by
        by_contra! no; apply dead; have e : i=0 := by omega
        rw [e]; exact Joined.first
      have inside : i<n := by by_contra! no; exact dead (.last no)
      let P := fun l => l ≤ i ∧ ∀ j, l ≤ j → j ≤ i → ¬Joined n hard seed j
      have haveL : ∃ l, P l := ⟨i, le_rfl, fun j a b => (le_antisymm a b) ▸ dead⟩
      let l := Nat.find haveL; have ls : P l := Nat.find_spec haveL
      have li := ls.1; have leftOff := ls.2 l le_rfl li
      have lp : 0<l := by
        by_contra! no; have zz : l=0 := by omega
        exact leftOff (zz ▸ Joined.first)
      have prev : Joined n hard seed (l - 1) := by
        by_contra out; apply Nat.find_min haveL (show l - 1<l by omega)
        refine ⟨by omega, ?_⟩; intro j lo hi; by_cases isL : l ≤ j
        · exact ls.2 _ isL hi
        · have z : j=l - 1 := by omega
          exact z ▸ out
      let R := fun z => i ≤ z ∧ Joined n hard seed z
      have haveR : ∃ z, R z := ⟨n, inside.le,.last le_rfl⟩
      let z := Nat.find haveR; have zs : R z := Nat.find_spec haveR
      have iz : i<z := lt_of_le_of_ne zs.1 (fun e => dead (e ▸ zs.2))
      have zn : z≤n := Nat.find_min' haveR ⟨inside.le,.last le_rfl⟩
      let r := z - 1; have ir : i ≤ r := by dsimp [r]; omega
      have succ : r + 1=z := by dsimp [r]; omega
      have allOff j (a : l ≤ j) (b : j≤r) : ¬Joined n hard seed j := by
        by_cases left : j ≤ i
        · exact ls.2 _ a left
        · intro on; apply Nat.find_min haveR (show j<z by dsimp [r] at b; omega)
          exact ⟨by omega, on⟩
      have next : Joined n hard seed (r + 1) := succ ▸ zs.2
      have lr : l<r := by
        by_contra! no; have e : r=l := by omega
        exact leftOff (.both prev (e ▸ next))
      refine ⟨l, r,⟨lp, lr, by dsimp [r]; omega, ?_, ?_, ?_⟩, li, ir⟩
      · by_contra soft; exact leftOff (.left soft prev)
      · by_contra soft; exact allOff r lr.le le_rfl (.right soft next)
      · intro j a b seeded; exact allOff j a b (.start seeded)
    · rintro ⟨l, r, b, a, c⟩ on; exact stop l r b on ⟨a, c⟩
  refine ⟨which, ?_, ?_⟩
  · intro full l r lp lr rn hl hr; by_contra missing
    have bar : block l r := ⟨lp, lr, rn, hl, hr, fun j a b s => missing ⟨j, a, b, s⟩⟩
    exact stop l r bar (full l) ⟨le_rfl, lr.le⟩
  · intro hit i; by_contra off; obtain ⟨l, r, b, _, _⟩ := (which i).1 off
    obtain ⟨lp, lr, rn, hl, hr, free⟩ := b
    obtain ⟨j, a, b, s⟩ := hit l r lp lr rn hl hr; exact free _ a b s

end MathlibExt.GameTheory.LocalAdoptionBarriers
