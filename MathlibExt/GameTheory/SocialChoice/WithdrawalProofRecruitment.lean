/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A recruitment budget robust to candidate withdrawals -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.WithdrawalProofRecruitment
open Finset

/-- **Target lead after recruiting voters who rank the two finalists at opposite ends.**
Let $d$ be their old pairwise margin and $w_i$ the old margin contribution of other
candidate $i$ when retained. These Borda margin inputs are given. When the remaining
other names form $S$, an additional ballot placing the target first and its rival
last adds $1+|S|$ points to their difference, regardless of the middle order.
No single ranking adds more. The recruited ballot mass may be fractional.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns voting
outcomes. The finalist margin decomposition is taken as input here. -/
def lead (d : ℝ) (w : ℕ → ℝ) (b : ℝ) (S : Finset ℕ) := d + (∑ i ∈ S, w i) + b * (1 + S.card)

/-- **Prefix deficits price a ballot drive before the remaining slate is known.**
Sort the $n$ optional candidates by increasing signed contribution, ties allowed.
The campaign wants a weak lead $L$ between two fixed finalists, after any subset of
the other names withdraws. The smallest nonnegative recruited mass is the largest
of zero and the following $n+1$ quotes: from $L-d$ subtract the first $j$ signed
contributions and divide by $j+1$, for $0≤j≤n$. Any feasible drive, even with
arbitrary recruit rankings, must cover each quote; ranking the target first and
its rival last suffices on every slate. At a binding prefix every least-cost drive
must secure the full possible contribution there. Integer recruitment rounds the bound up.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes a voting
rule. The robust recruitment cost across later withdrawals is derived here. -/
theorem threshold (n : ℕ) (d L : ℝ) (w : ℕ → ℝ) (sorted : MonotoneOn w (Set.Iio n)) :
    let quote := fun j : ℕ => (L - d-∑ i ∈ range j, w i) / (1 + j)
    let K := max 0 ((range (n + 1)).sup' (nonempty_range_iff.mpr (by omega)) quote)
    (∀ b : ℝ, (0≤b ∧ ∀ S ⊆ range n, L≤lead d w b S) ↔ K≤b) ∧
      ∀ b (extra : Finset ℕ → ℝ), 0≤b → (∀ S ⊆ range n, extra S≤b * (1 + S.card)) →
        (∀ S ⊆ range n, L≤d + (∑ i ∈ S, w i) + extra S) →
          K≤b ∧ (b=K → ∀ j≤n, quote j=K → extra (range j)=b * (1 + j)) := by
  classical
  intro quote K
  let adverse := fun b : ℝ => (range n).filter (fun i => w i< -b)
  have sumform b S : lead d w b S=d + b+∑ i ∈ S, (w i + b) := by
    simp [lead, sum_add_distrib]; ring
  have worst b S (sub : S ⊆ range n) : lead d w b (adverse b)≤lead d w b S := by
    rw [sumform, sumform]; apply add_le_add_right
    have q : ∑ i ∈ adverse b \ S, (w i + b)≤0 := sum_nonpos (by
      intro i hi; have h := (mem_filter.mp (mem_sdiff.mp hi).1).2; linarith only [h])
    have r : 0≤∑ i ∈ S \ adverse b, (w i + b) := sum_nonneg (by
      intro i hi; have z := mem_sdiff.mp hi
      have non : ¬w i< -b := fun k => z.2 (mem_filter.mpr ⟨sub z.1, k⟩)
      linarith only [not_lt.mp non])
    have l1 := sum_sdiff (f := fun i => w i + b) (inter_subset_left (s₁ := adverse b) (s₂ := S))
    have l2 := sum_sdiff (f := fun i => w i + b) (inter_subset_right (s₁ := adverse b) (s₂ := S))
    have e1 : adverse b \ (adverse b ∩ S)=adverse b \ S := by
      ext i; simp only [mem_sdiff, mem_inter]; tauto
    have e2 : S \ (adverse b ∩ S)=S \ adverse b := by
      ext i; simp only [mem_sdiff, mem_inter]; tauto
    rw [e1] at l1; rw [e2] at l2
    linarith only [q, r, l1, l2]
  have initial b : adverse b=range (adverse b).card := by
    have sub : adverse b ⊆ range n := filter_subset ..
    apply eq_of_subset_of_card_le _ (by rw [card_range])
    intro i hi; apply mem_range.mpr
    have small : range (i + 1) ⊆ adverse b := by
      intro j jj; have ji : j ≤ i := by simpa using mem_range.mp jj
      have il := mem_range.mp (sub hi); have jl := ji.trans_lt il
      exact mem_filter.mpr ⟨mem_range.mpr jl, (sorted jl il ji).trans_lt (mem_filter.mp hi).2⟩
    have c := card_le_card small; rw [card_range] at c; omega
  have test j b : quote j≤b ↔ L≤lead d w b (range j) := by
    dsimp [quote, lead]; rw [card_range, div_le_iff₀ (by positivity)]; constructor <;>
      intro h <;> linarith only [h]
  have crit b : (0≤b ∧ ∀ S ⊆ range n, L≤lead d w b S) ↔ K≤b := by
    dsimp [K]; rw [max_le_iff, sup'_le_iff]; constructor
    · rintro ⟨hb, all⟩; refine ⟨hb, ?_⟩; intro j hj
      exact (test ..).2 (all (range j) (range_mono (by simpa using mem_range.mp hj)))
    · rintro ⟨hb, all⟩; refine ⟨hb, ?_⟩; intro S hs; apply le_trans _ (worst b S hs)
      have lim := card_le_card (filter_subset (fun i => w i< -b) (range n)); rw [card_range] at lim
      have ix : (adverse b).card ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le lim)
      have e := (test ..).1 (all _ ix); rwa [← initial b] at e
  refine ⟨crit, ?_⟩; intro b extra hb cap good; constructor
  · apply (crit b).1; refine ⟨hb, ?_⟩
    intro S hs; exact (good S hs).trans (add_le_add_right (cap S hs) _)
  · intro eq j hj tie; have rate : quote j=b := tie.trans eq.symm
    dsimp [quote] at rate; rw [div_eq_iff (by positivity)] at rate
    have h := good _ (range_mono hj); have k := cap _ (range_mono hj); rw [card_range] at k
    linarith only [rate, h, k]

end MathlibExt.GameTheory.WithdrawalProofRecruitment
