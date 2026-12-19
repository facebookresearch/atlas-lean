/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Share tender profiles exactly at the takeover threshold -/

@[expose] public section
namespace MathlibExt.GameTheory.PivotalTenderFiber
open Finset

/-- **Holding or selling one share in a conditional tender offer.** A bid lapses below
$k$ tenders, leaving each holder its standalone value $u_i$. On success a tenderer gets
the common price $p$ and a holdout retains a share worth $w_i$. The input $t$ counts
other tenderers. Every tendered share is purchased on success; there is no proration.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, treats a shareholder
threshold. The payoffs for a conditional acquisition offer are defined here. -/
def receipt (k t : ℕ) (u w p : ℝ) (sell : Bool) :=
  if k ≤ t + (if sell then 1 else 0) then (if sell then p else w) else u

/-- **Which groups sustain a takeover with exactly enough tenders?** Suppose a successful
acquisition does not reduce anyone's holdout value. At price $p$ let $M$ be the holders
whose post-acquisition share is worth strictly less than $p$, and let $E$ contain those
whose standalone share is worth at most $p$. With positive threshold $k$, exactly the
size-$k$ sets containing $M$ and contained in $E$ are pure equilibria at the threshold.
They exist exactly when $|M|≤k≤|E|$. Their count is zero below the mandatory count, and
otherwise equals the number of ways to choose $k-|M|$ additional names from $E$ outside
$M$. Equality with either reservation value permits indifference. This does not count
failed takeovers or oversubscribed equilibria.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, gives a stockholder
voting example. The conditional-tender equilibrium family and count are proved here. -/
theorem countAt {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (pos : 0 < k) (u w : I → ℝ)
    (gain : ∀ i, u i ≤ w i) (p : ℝ) :
    let M := univ.filter fun i => w i < p; let E := univ.filter fun i => u i ≤ p
    let eq := fun S : Finset I => S.card=k ∧
      (∀ i ∈ S, receipt k (S.card - 1) (u i) (w i) p false ≤
        receipt k (S.card - 1) (u i) (w i) p true) ∧
      ∀ i ∉ S, receipt k S.card (u i) (w i) p true ≤ receipt k S.card (u i) (w i) p false
    (∀ S, eq S ↔ S.card=k ∧ M ⊆ S ∧ S ⊆ E) ∧
      ((∃ S, eq S) ↔ M.card ≤ k ∧ k ≤ E.card) ∧
      (univ.filter eq).card=if k < M.card then 0 else (E.card - M.card).choose (k - M.card) := by
  classical
  intro M E eq
  have sub : M ⊆ E :=
    fun i hi => mem_filter.mpr ⟨mem_univ _, (gain i).trans (mem_filter.mp hi).2.le⟩
  have law S : eq S ↔ S.card=k ∧ M ⊆ S ∧ S ⊆ E := by
    by_cases sz : S.card=k
    · dsimp [eq]; simp [sz, receipt, show ¬k ≤ k - 1 by omega, show k ≤ k - 1 + 1 by omega]
      dsimp [M, E]; simp only [subset_iff, mem_filter, mem_univ, true_and]; grind
    · simp [eq, sz]
  have build (T : Finset I) (h : T ⊆ E \ M) (sz : T.card=k - M.card) (en : M.card ≤ k) :
      eq (T ∪ M) := by
    have dis : Disjoint T M := disjoint_left.mpr (fun i it im => (mem_sdiff.mp (h it)).2 im)
    apply (law _).2; rw [card_union_of_disjoint dis]; refine ⟨by omega, by grind, ?_⟩
    exact union_subset ((h.trans sdiff_subset)) sub
  have ex : (∃ S, eq S) ↔ M.card ≤ k ∧ k ≤ E.card := by
    constructor
    · rintro ⟨S, h⟩; obtain ⟨sz, inM, inE⟩ := (law S).1 h
      exact ⟨(card_le_card inM).trans_eq sz, sz.symm.trans_le (card_le_card inE)⟩
    · rintro ⟨lo, hi⟩; have h : k - M.card ≤ (E \ M).card := by rw [card_sdiff_of_subset sub]; omega
      obtain ⟨T, tm, tc⟩ := exists_subset_card_eq h; exact ⟨_, build T tm tc lo⟩
  refine ⟨law, ex, ?_⟩; split_ifs with small
  · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro S mem
    exact small.not_ge ((ex.mp ⟨S, (mem_filter.mp mem).2⟩).1)
  · rw [← card_sdiff_of_subset sub,← card_powersetCard]; apply card_bij (fun S _ => S \ M)
    · intro S mem; obtain ⟨sz, low, high⟩ := (law S).1 (mem_filter.mp mem).2
      apply mem_powersetCard.mpr; refine ⟨?_, by rw [card_sdiff_of_subset low, sz]⟩
      intro i hi; exact mem_sdiff.mpr ⟨high (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩
    · intro S sm T tm same; have x := ((law S).1 (mem_filter.mp sm).2).2.1
      have y := ((law T).1 (mem_filter.mp tm).2).2.1
      rw [← sdiff_union_of_subset x,← sdiff_union_of_subset y, same]
    · intro T tm; obtain ⟨subT, sz⟩ := mem_powersetCard.mp tm
      refine ⟨T ∪ M, mem_filter.mpr ⟨mem_univ _, build _ subT sz (by omega)⟩, ?_⟩
      ext i; have h : i ∈ T → i ∉ M := fun z => (mem_sdiff.mp (subT z)).2; grind

end MathlibExt.GameTheory.PivotalTenderFiber
