/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # A single adjacent ranking swap can move every stable partner -/

@[expose] public section
namespace MathlibExt.GameTheory.PrioritySwapDisplacement

/-- **Strict proposer ranking in a common-priority market.** With $n≥2$ names on each
side, proposer $i$ ranks its own name first, then the next name cyclically, then all
others in increasing order. In the changed profile proposer zero interchanges its
first two names; nothing else moves. Lower numbers are better. Every receiver ranks
the proposers in increasing order of their indices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.3, p. 189, asks about a changed
ranking in deferred acceptance. The common-priority preference family is defined here. -/
def rank (n : ℕ) (change : Bool) (i j : ℕ) :=
  let next := if i + 1<n then i + 1 else 0
  if j=i then (if change && i=0 then 1 else 0)
  else if j=next then (if change && i=0 then 0 else 1) else j + 2

/-- **One adjacent swap changes all partners even when both stable matchings are unique.**
For every finite market size $n≥2$, before the swap the identity assignment is the only
stable one. After the swap the unique stable assignment sends each proposer to the next
receiver cyclically; no proposer keeps its old receiver. Stability means a bijection
with no pair who strictly prefer one another to their current partners. With the common
receiver priority, it is enough to test whether an earlier proposer wants a later one's
receiver. The rankings really are strict, the two changed positions are zero and one,
and every other position of every list keeps its original rank.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.3, p. 189, asks about changing a
reported preference. The arbitrarily long displacement under one swap is proved here. -/
theorem displacement (n : ℕ) (two : 2 ≤ n) :
    let next := fun i : Fin n =>
      (⟨if i.val + 1<n then i.val + 1 else 0, by split <;> omega⟩ : Fin n)
    let stable := fun ch (f : Fin n → Fin n) => Function.Bijective f ∧
      ∀ i j : Fin n, i<j → rank n ch i (f i) ≤ rank n ch i (f j)
    (∀ ch (i : Fin n), Function.Injective (fun j : Fin n => rank n ch i j)) ∧
      rank n false 0 0=0 ∧ rank n false 0 1=1 ∧ rank n true 0 0=1 ∧ rank n true 0 1=0 ∧
      (∀ i j : Fin n, i.val≠0 ∨ 2≤j.val → rank n true i j=rank n false i j) ∧
      (∀ f, stable false f ↔ f=id) ∧ (∀ f, stable true f ↔ f=next) ∧ ∀ i, next i≠i := by
  intro next stable
  have diff (i : Fin n) : next i≠i := by
    intro eq; have h := congrArg Fin.val eq; dsimp only [next] at h; split at h <;> omega
  have inj : Function.Injective next := by
    intro i j e
    apply Fin.ext; have eq := congrArg Fin.val e; dsimp only [next] at eq; split_ifs at eq <;> omega
  have ranks ch (i : Fin n) : Function.Injective (fun j : Fin n => rank n ch i j) := by
    intro a b e; apply Fin.ext; cases ch <;> simp [rank] at e <;> split_ifs at e <;> omega
  have old : stable false id := by
    refine ⟨Function.bijective_id, ?_⟩; intro i j _; simp [rank]
  have rot : stable true next := by
    refine ⟨(Finite.injective_iff_bijective).1 inj, ?_⟩; intro i j ij
    have notsame : (next i).val≠i.val := fun h => diff i (Fin.ext h)
    have jn : (next j).val≠(next i).val := fun h => ij.ne ((inj (Fin.ext h)).symm)
    have first : (next j).val=i.val → i.val=0 := by
      intro h; dsimp only [next] at h; split at h <;> omega
    dsimp only [next, rank] at *; simp only [Bool.true_and, decide_eq_true_eq]
    split_ifs <;> omega
  have unique ch f g (hf : stable ch f) (hg : stable ch g) : f=g := by
    funext i; induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_contra ne
      obtain ⟨a, ea⟩ := hf.1.2 (g i); obtain ⟨b, eb⟩ := hg.1.2 (f i)
      have ahead : i<a := by
        rcases lt_trichotomy i a with h | h|h
        · exact h
        · subst a; exact (ne ea).elim
        · rw [ih a h] at ea; exact (h.ne (hg.1.1 ea)).elim
      have behind : i<b := by
        rcases lt_trichotomy i b with h | h|h
        · exact h
        · subst b; exact (ne eb.symm).elim
        · rw [← ih b h] at eb; exact (h.ne (hf.1.1 eb)).elim
      have l := hf.2 _ _ ahead; have r := hg.2 _ _ behind
      rw [ea] at l; rw [eb] at r; exact ne (ranks ch i (le_antisymm l r))
  have cut : 1<n := by omega
  refine ⟨ranks, ?_, ?_, ?_, ?_, ?_, ?_, ?_, diff⟩
  · simp [rank]
  · simp [rank, cut]
  · simp [rank]
  · simp [rank, cut]
  · intro i j h; simp [rank]; split_ifs <;> omega
  · intro f; exact ⟨fun h => unique false f id h old, fun e => e ▸ old⟩
  · intro f; exact ⟨fun h => unique true f next h rot, fun e => e ▸ rot⟩

end MathlibExt.GameTheory.PrioritySwapDisplacement
