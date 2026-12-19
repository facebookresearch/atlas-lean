/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Counting successful positional ballots -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.StrategicBallotCount
open Finset

/-- **Product of remaining positional capacities.** A target has already been placed
first and thereby reaches total score $T$. There are $n$ remaining positions, awarding
scores $v_j$. List the rivals in nondecreasing order of their scores before this ballot.
For a rival of score $u$, its capacity is the number of remaining positions where its total
would not exceed $T$. Multiply its capacity less the number of later rivals, truncated at
zero, over all rivals; the product over no rivals is one. Equal scores retain distinct
rivals and distinct ballot positions.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 222, describes positional points in
the Borda count. The ballot capacity product is defined here. -/
def ways (n : ℕ) (v : ℕ → ℝ) (T : ℝ) : List ℝ → ℕ
  | [] => 1
  | u::us => ((range n |>.filter (fun j => u + v j ≤ T)).card - us.length) * ways n v T us

private def candidates (n : ℕ) (v : ℕ → ℝ) (T : ℝ) : List ℝ → Finset (List ℕ)
  | [] => {[]}
  | u::us => (candidates n v T us).biUnion fun xs =>
      (((range n).filter fun j => u + v j ≤ T)\xs.toFinset).image (fun j => j::xs)

private theorem partner {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ j ∈ xs, ∃ z ∈ ys, R j z := by
  induction h with
  | nil => simp
  | cons rel _ ih =>
    intro j hj; rcases List.mem_cons.mp hj with rfl|mem
    · exact ⟨_, List.mem_cons_self, rel⟩
    · obtain ⟨z, m, v⟩ := ih _ mem; exact ⟨z, List.mem_cons_of_mem _ m, v⟩

/-- **Exact number of target-winning ballots.** With $n$ rivals and $n$ positions left,
a ballot is a list of distinct position indices, one for each rival in score order. The
number giving the target at least a tie for first place is exactly the capacity product.
An index must lie between zero and $n-1$ inclusive. The rival with the smallest score
has the most permissible positions. No independence of rivals' position assignments is
assumed. In particular, a zero product is an impossibility certificate, not an estimate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 222, ranks candidates by their total
positional points. The winning-ballot enumeration is proved here. -/
theorem census (n : ℕ) (v : ℕ → ℝ) (T : ℝ) (us : List ℝ) (sorted : us.Pairwise (· ≤ ·))
    (size : us.length = n) : ∃ S : Finset (List ℕ),
    (∀ xs, xs ∈ S ↔ xs.Nodup ∧ List.Forall₂ (fun j u => j < n ∧ u + v j ≤ T) xs us) ∧
      S.card=ways n v T us ∧ ∀ xs ∈ S, xs.length=n := by
  classical
  let A := fun u => (range n).filter fun j => u + v j ≤ T
  let rel := fun (j : ℕ) (u : ℝ) => j < n ∧ u + v j ≤ T
  have mem (ys) (xs : List ℕ) : xs ∈ candidates n v T ys ↔ xs.Nodup ∧ List.Forall₂ rel xs ys := by
    induction ys generalizing xs with
    | nil => cases xs <;> simp [candidates]
    | cons u us ih =>
      constructor
      · intro h; obtain ⟨tail, ht, h⟩ := mem_biUnion.mp h
        obtain ⟨j, hj, rfl⟩ := mem_image.mp h; obtain ⟨slot, fresh⟩ := mem_sdiff.mp hj
        obtain ⟨nd, rr⟩ := (ih tail).1 ht; obtain ⟨jn, cap⟩ := mem_filter.mp slot
        exact ⟨List.nodup_cons.mpr ⟨by simpa using fresh, nd⟩,.cons ⟨mem_range.mp jn, cap⟩ rr⟩
      · rintro ⟨nd, h⟩; cases h with
        | cons head tail =>
          obtain ⟨fresh, uniq⟩ := List.nodup_cons.mp nd
          apply mem_biUnion.mpr; refine ⟨_, (ih _).2 ⟨uniq, tail⟩, mem_image.mpr ⟨_, ?_, rfl⟩⟩
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr head.1, head.2⟩, by simpa using fresh⟩
  have all (ys : List ℝ) (sort : ys.Pairwise (· ≤ ·)) :
      (candidates n v T ys).card=ways n v T ys := by
    induction ys with
    | nil => simp [candidates, ways]
    | cons u ys ih =>
      obtain ⟨least, tail⟩ := List.pairwise_cons.mp sort
      let G := fun xs : List ℕ => (A u\xs.toFinset).image (fun j => j::xs)
      have count xs (h : xs ∈ candidates n v T ys) : (G xs).card=(A u).card - ys.length := by
        obtain ⟨nd, ok⟩ := (mem _ _).1 h
        have sub : xs.toFinset ⊆ A u := by
          intro j hj; obtain ⟨z, hz, zj⟩ := partner ok j (List.mem_toFinset.mp hj)
          exact mem_filter.mpr ⟨mem_range.mpr zj.1, le_trans (add_le_add_left (least z hz) _) zj.2⟩
        dsimp only [G]; rw [card_image_of_injective _ (fun _ _ e => (List.cons.inj e).1),
          card_sdiff_of_subset sub, List.toFinset_card_of_nodup nd, ok.length_eq]
      change ((candidates n v T ys).biUnion G).card=(_ - ys.length) * ways n v T ys
      rw [card_biUnion]; swap
      · intro x _ y _ ne; apply disjoint_left.mpr; intro z hx hy
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx; obtain ⟨j, _, e⟩ := mem_image.mp hy
        exact ne (List.cons.inj e).2.symm
      rw [sum_congr rfl count, sum_const, smul_eq_mul, ih tail, mul_comm]
  exact ⟨_, mem us, all us sorted, fun xs h => ((mem us xs).1 h).2.length_eq.trans size⟩

end MathlibExt.GameTheory.StrategicBallotCount
