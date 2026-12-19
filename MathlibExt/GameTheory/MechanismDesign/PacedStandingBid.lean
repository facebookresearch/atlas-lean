/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Standing bids under a revision-speed restriction -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PacedStandingBid
open Finset

/-- **Missed surplus against a public rival quote.** A quote $r$ and own use value
$v≥r$ are known for the date under consideration. Ties go to the standing bidder,
who pays its own bid on winning. The date-specific hindsight choice bids exactly
$r$. Missed surplus compares that choice with the standing bid, allowing a loss
if the standing bid exceeds the use value. Abstaining costs nothing.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
returns. Rival quotes and standing-bid payments are specified here. -/
def regret (v r b : ℝ) := (v - r) - (if r≤b then v - b else 0)

/-- **A pair of dates prices the inability to revise a standing bid immediately.**
On any nonempty finite calendar let public rival quotes be nonnegative and no higher
than use values. Standing bids are nonnegative and may differ by at most a nonnegative
revision rate times elapsed time. The least uniform regret budget is the largest,
over ordered dates $i,j$, of the smaller of the available surplus at $i$ and the rival
quote drop from $i$ to $j$ net of permitted revision. For any budget at least this
large the pointwise least feasible bid is explicit: at its own date each opportunity
with surplus strictly above budget requires the rival quote, and at all other dates
requires zero, before enforcing the revision limit in both directions. Opportunities
exactly at the budget need not be won. Real dates may coincide.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns comparisons
among choices. The path constraint and its sharp pair witness are derived here. -/
theorem path {I : Type*} [Fintype I] [Nonempty I] (t v r : I → ℝ) (c : ℝ) (rate : 0 ≤ c)
    (quotes : ∀ i, 0 ≤ r i ∧ r i ≤ v i) :
    let dist := fun i j => c*|t i - t j|
    let need := fun ij : I × I => min (v ij.1 - r ij.1) (r ij.1 - r ij.2 - dist ij.1 ij.2)
    let K := univ.sup' univ_nonempty need
    let base := fun d i => if d<v i - r i then r i else 0
    let bid := fun d j => univ.sup' univ_nonempty (fun i => base d i - dist i j)
    let ok := fun d (b : I → ℝ) => (∀ i, 0≤b i ∧ regret (v i) (r i) (b i)≤d) ∧
      ∀ i j,|b i - b j|≤dist i j
    (∃ i j, K=need (i, j)) ∧ ∀ d : ℝ, ((∃ b, ok d b) ↔ K≤d) ∧
      (K≤d → ok d (bid d) ∧ ∀ b, ok d b → ∀ j, bid d j≤b j) := by
  classical
  intro dist need K base bid ok
  have nn i j : 0≤dist i j := mul_nonneg rate (abs_nonneg _)
  have diag i : dist i i=0 := by simp [dist]
  have tri i j k : dist i k≤dist i j + dist j k := by
    dsimp [dist]; rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ rate; exact abs_sub_le ..
  have sym i j : dist i j=dist j i := by dsimp [dist]; rw [abs_sub_comm]
  have dom i j : need (i, j)≤K := le_sup' need (mem_univ _)
  have kn : 0≤K := by
    let i := Classical.arbitrary I; apply le_trans _ (dom i i)
    dsimp [need]; rw [diag]; simp [(quotes i).2]
  have test d (b : I → ℝ) i (nd : 0≤d) : (0≤b i ∧ regret (v i) (r i) (b i)≤d) ↔
      base d i≤b i ∧ b i≤r i + d := by
    have rr := (quotes i).1; dsimp [base, regret]; split_ifs <;> constructor <;>
      rintro ⟨h, k⟩ <;> constructor <;> linarith
  have forced d b (h : ok d b) : K≤d := by
    apply (sup'_le_iff _ _).mpr; rintro ⟨i, j⟩ _; dsimp [need]
    have x := (h.1 i).2; have y := (h.1 j).2
    have move := (abs_le.mp (h.2 i j)).2
    dsimp [regret] at x y; split_ifs at x y <;> apply min_le_iff.mpr <;>
      first | left; linarith | right; linarith
  have bottom d j : base d j≤bid d j := by
    have v := le_sup' (fun i => base d i - dist i j) (mem_univ j); rwa [diag, sub_zero] at v
  have least d b (h : ok d b) j : bid d j≤b j := by
    apply (sup'_le_iff _ _).mpr; intro i _
    have x := ((test d b i (kn.trans (forced d b h))).1 (h.1 i)).1
    linarith only [x, (abs_le.mp (h.2 i j)).2]
  have works d (kd : K≤d) : ok d (bid d) := by
    have nd := kn.trans kd; constructor
    · intro j; apply (test d _ j nd).2; refine ⟨bottom d j, (sup'_le_iff _ _).mpr ?_⟩; intro i _
      have u := (dom i j).trans kd; dsimp [need] at u; rcases min_le_iff.mp u with v|v
      · simp only [base, not_lt.mpr v,↓reduceIte]; linarith only [nn i j, (quotes j).1, nd]
      · dsimp [base]; split_ifs <;> linarith only [v, nn i j, (quotes j).1, nd]
    · have one j k : bid d j≤bid d k + dist j k := by
        apply (sup'_le_iff _ _).mpr; intro i _
        have z := le_sup' (fun i => base d i - dist i k) (mem_univ i)
        linarith only [z, tri i j k]
      intro i j; apply abs_le.mpr; have u := one i j; have v := one j i; rw [sym j i] at v
      exact ⟨by linarith only [v], by linarith only [u]⟩
  obtain ⟨ij, _, best⟩ := exists_mem_eq_sup' univ_nonempty need
  refine ⟨⟨ij.1, ij.2, best⟩, ?_⟩; intro d
  exact ⟨⟨fun ⟨b, h⟩ => forced d b h, fun kd => ⟨_, works d kd⟩⟩, fun kd => ⟨works d kd, least d⟩⟩

end MathlibExt.GameTheory.PacedStandingBid
