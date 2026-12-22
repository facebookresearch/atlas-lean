/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Plurality winners with lists of possible ballots -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PluralityListCapacity

open Finset

private theorem slots {I C : Type*} [Fintype I] [DecidableEq C]
    (L : I → Finset C) (cap : C → ℕ) :
    (∃ f : I → C, (∀ i, f i ∈ L i) ∧ ∀ c, (univ.filter (fun i => f i=c)).card ≤ cap c) ↔
      ∀ S : Finset I, S.card ≤ ∑ c ∈ S.biUnion L, cap c := by
  classical
  let T := fun i => (L i).sigma (fun c => (univ : Finset (Fin (cap c))))
  have count (S : Finset I) : (S.biUnion T).card = ∑ c ∈ S.biUnion L, cap c := by
    have eq : S.biUnion T = (S.biUnion L).sigma (fun c => (univ : Finset (Fin (cap c)))) := by
      ext ⟨c, k⟩; simp [T, mem_biUnion]
    rw [eq, card_sigma]; simp
  simp_rw [← count]; rw [all_card_le_biUnion_card_iff_exists_injective]; constructor
  · rintro ⟨f, ok, room⟩
    let F := fun c => ↥(univ.filter (fun i : I => f i=c))
    have bound (c) : Fintype.card (F c) ≤ cap c := by
      dsimp only [F]; rw [Fintype.card_coe]; exact room c
    let assign := fun (c) (i : F c) => Fin.castLE (bound c) (Fintype.equivFin _ i)
    let g := fun i : I => (⟨f i, assign (f i) ⟨i, by simp⟩⟩ : Σ c, Fin (cap c))
    refine ⟨g, ?_, fun i => by simp [T, g, ok i]⟩
    intro i j e
    let decode (z : Σ c, Fin (cap c)) : Option I :=
      if hz : z.2.val < Fintype.card (F z.1) then
        some (((Fintype.equivFin (F z.1)).symm ⟨z.2.val, hz⟩).val) else none
    have recover k : decode (g k)=some k := by
      dsimp [decode, g, assign]; simp
    exact Option.some.inj ((recover i).symm.trans ((congrArg decode e).trans (recover j)))
  · rintro ⟨g, inj, ok⟩; refine ⟨fun i => (g i).1, fun i => (mem_sigma.mp (ok i)).1, ?_⟩
    intro c; let S := univ.filter (fun i : I => (g i).1=c)
    let seat (i : S) : Fin (cap c) := ⟨(g i.1).2.val, by
      exact lt_of_lt_of_eq (g i.1).2.isLt (congrArg cap (mem_filter.mp i.2).2)⟩
    have inj' : Function.Injective seat := by
      intro i j e; apply Subtype.ext; apply inj
      have a := (mem_filter.mp i.2).2; have b := (mem_filter.mp j.2).2
      have v : (g i.1).2.val=(g j.1).2.val := congrArg Fin.val e
      generalize g i.1 = u at a v ⊢; generalize g j.1 = w at b v ⊢
      obtain ⟨k, x⟩ := u; obtain ⟨l, y⟩ := w; dsimp at a b v; subst k; subst l
      exact congrArg (Sigma.mk c) (Fin.ext v)
    simpa only [Fintype.card_coe, Fintype.card_fin, S] using Fintype.card_le_of_injective seat inj'

/-- **A possible plurality co-winner from partial first-place ballots.** The target begins
with $a$ known votes, and each rival $c$ with $b_c$. Of the incomplete ballots, $m$ allow the
target and some listed alternatives; every remaining ballot $i$ must select a rival on its
own list $L_i$. Ties count as wins. A completion making the target a co-winner exists if and
only if no known rival score exceeds $T=a+m$ and every subset of the remaining ballots has
size at most the sum of $\max(0,T-b_c)$ over the union of its lists. Capacity counts once per
rival, however many ballots list it. Empty lists, exhausted capacities, and zero voters are
allowed. When the test succeeds, all $m$ target-eligible votes can be given to the target.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1, p. 216, describes plurality, and
Theorem 3.2.2, p. 60, gives the marriage criterion. The completion test is proved here. -/
theorem possible {I C : Type*} [Fintype I] [DecidableEq C]
    (a m : ℕ) (b : C → ℕ) (L : I → Finset C) (A : Fin m → Finset C) :
    (∃ (f : I → C) (g : Fin m → Option C), (∀ i, f i ∈ L i) ∧
      (∀ j c, g j = some c → c ∈ A j) ∧ ∀ c,
        b c + (univ.filter (fun i => f i=c)).card + (univ.filter (fun j => g j=some c)).card ≤
          a + (univ.filter (fun j => g j=none)).card) ↔
      (∀ c, b c ≤ a + m) ∧ ∀ S : Finset I, S.card ≤ ∑ c ∈ S.biUnion L, (a + m - b c) := by
  classical
  rw [← slots L (fun c => a + m - b c)]; constructor
  · rintro ⟨f, g, ok, _, win⟩; have ht : (univ.filter (fun j => g j=none)).card ≤ m := by
      simpa using card_le_card (filter_subset (fun j => g j=none) univ)
    refine ⟨fun c => by have w := win c; omega, f, ok, ?_⟩
    intro c; have w := win c; omega
  · rintro ⟨start, f, ok, cap⟩; refine ⟨f, fun _ => none, ok, by simp, ?_⟩
    intro c; simp; have b₁ := start c; have b₂ := cap c; omega

end MathlibExt.GameTheory.PluralityListCapacity
