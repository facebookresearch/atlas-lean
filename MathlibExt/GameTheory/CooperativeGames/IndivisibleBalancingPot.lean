/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Cash equalization without randomizing indivisible property -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.IndivisibleBalancingPot
open Finset

/-- **Bargaining product under a deterministic asset award.** The parties agree on each
asset's nonnegative value. The first receives the assets in $S$ and cash $x$ from a pot
$M≥0$. The second receives all other assets and the remaining cash. Both disagreement
gains are zero. There are no lotteries over asset ownership, no borrowing and no other
transfers. The feasible utility frontier need not be convex.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, gives the Nash
product criterion. Its application to deterministic asset partitions is specified here. -/
def gainsProduct {I : Type*} [Fintype I] (v : I → ℝ) (M : ℝ) (S : Finset I) (x : ℝ) :=
  ((∑ i ∈ S, v i) + x) * ((∑ i, v i) - (∑ i ∈ S, v i) + M - x)

/-- **The smallest partition discrepancy is the exact cash threshold for equal gains.**
For finitely many assets, let $W$ be total asset value and $d_S=2v(S)-W$ the signed asset imbalance.
Write $D$ for the minimum of $|d_S|$ over all ownership splits. With pot $M≥0$, four times the best
product is $(W+M)^2-\max(0,D-M)^2$. A split $S$ is optimal precisely when $|d_S|≤\max(D,M)$, and
then its first-party cash award is uniquely $(M-d_S)/2$ clipped to $[0,M]$. In particular, below $D$
only minimum-discrepancy partitions work. At or above $D$ every partition whose discrepancy the cash
can erase is optimal. These statements include an empty asset set, zero-valued assets and
equal-value ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, specifies the
objective. The attainable maximum and deterministic partition test are derived here. -/
theorem pot {I : Type*} [Fintype I] (v : I → ℝ) (M : ℝ) (fund : 0 ≤ M) :
    let W := ∑ i, v i; let d := fun S : Finset I => 2 * (∑ i ∈ S, v i) - W
    let D := (univ : Finset (Finset I)).inf' univ_nonempty fun S => |d S|
    let cash := fun S => min M (max 0 ((M - d S) / 2)); let loss := max 0 (D - M)
    let best := ((W + M) ^ 2 - loss ^ 2) / 4
    (∀ i, 0 ≤ v i) → IsGreatest {z | ∃ S x, x ∈ Set.Icc 0 M ∧ gainsProduct v M S x=z} best ∧
      (∀ S x, x ∈ Set.Icc 0 M → (gainsProduct v M S x=best ↔ |d S| ≤ max D M ∧ x=cash S)) ∧
      ((∃ S x, x ∈ Set.Icc 0 M ∧ (∑ i ∈ S, v i) + x=(W + M) / 2) ↔ D ≤ M) ∧
      ∀ S x, x ∈ Set.Icc 0 M → 0 ≤ gainsProduct v M S x := by
  classical
  intro W d D cash loss best nonneg
  obtain ⟨S, _, eq⟩ := exists_mem_eq_inf' (s := (univ : Finset (Finset I))) univ_nonempty
    (fun s => |d s|); change D=|d S| at eq
  have low s : D ≤ |d s| := inf'_le _ (mem_univ s)
  have scale s x : 4 * gainsProduct v M s x=(W + M) ^ 2 - (d s + 2 * x - M) ^ 2 := by
    dsimp [gainsProduct, W, d]; ring
  have box s : cash s ∈ Set.Icc 0 M := ⟨le_min fund (le_max_left ..), min_le_left ..⟩
  have projection s x (hx : x ∈ Set.Icc 0 M) :
      max 0 (|d s|-M) ≤ |d s + 2 * x - M| ∧ (|d s + 2 * x - M|=max 0 (|d s|-M) ↔ x=cash s) := by
    rcases le_or_gt (d s) (-M) with l|l
    · have dc : d s ≤ 0 := by linarith
      rw [abs_of_nonpos dc, max_eq_right (by linarith), abs_of_nonpos (by linarith [hx.2])]
      have cap : cash s=M :=
        min_eq_left (le_trans (by linarith : M ≤ (M - d s) / 2) (le_max_right ..))
      rw [cap]; constructor
      · linarith [hx.2]
      · constructor <;> intro h <;> linarith only [h]
    · rcases le_or_gt (d s) M with h | h
      · have ca : cash s=(M - d s) / 2 := by
          dsimp [cash]; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        rw [max_eq_left (by rw [sub_nonpos, abs_le]; constructor <;> linarith), ca]
        refine ⟨abs_nonneg _, ?_⟩; rw [abs_eq_zero]; constructor <;> intro k <;> linarith only [k]
      · have dc : 0 ≤ d s := by linarith
        rw [abs_of_nonneg dc, max_eq_right (by linarith), abs_of_nonneg (by linarith [hx.1])]
        have ca : cash s=0 := by dsimp [cash]; rw [max_eq_left (by linarith), min_eq_right fund]
        rw [ca]; constructor
        · linarith [hx.1]
        · constructor <;> intro k <;> linarith only [k]
  have cmp s : loss ≤ max 0 (|d s|-M) := max_le_max_left _ (sub_le_sub_right (low s) M)
  have eqLoss s : max 0 (|d s|-M)=loss ↔ |d s| ≤ max D M := by
    dsimp [loss]; have h := low s; grind
  have win s x (hx : x ∈ Set.Icc 0 M) : gainsProduct v M s x ≤ best ∧
      (gainsProduct v M s x=best ↔ |d s| ≤ max D M ∧ x=cash s) := by
    have l := (cmp s).trans (projection s x hx).1
    have ln : 0 ≤ loss := le_max_left ..
    have sq := (sq_le_sq₀ ln (abs_nonneg _)).2 l; rw [sq_abs] at sq
    have sc := scale s x
    refine ⟨by dsimp [best]; linarith only [sq, sc], ?_⟩
    have e : gainsProduct v M s x=best ↔ |d s + 2 * x - M|=loss := by
      dsimp [best]; constructor
      · intro k; apply (sq_eq_sq₀ (abs_nonneg _) ln).1; rw [sq_abs]; linarith only [sc, k]
      · intro k; have z := congrArg (fun y : ℝ => y ^ 2) k
        simp only [sq_abs] at z; linarith only [z, sc]
    rw [e,← eqLoss,← (projection s x hx).2]
    constructor <;> intro h <;> grind [(projection s x hx).1, cmp s]
  have attain := (win S (cash S) (box S)).2.2 ⟨eq ▸ le_max_left .., rfl⟩
  refine ⟨⟨⟨S, cash S, box S, attain⟩, ?_⟩, fun s x hx => (win s x hx).2,⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨s, x, h, rfl⟩; exact (win _ _ h).1
  · rintro ⟨s, x, h, balance⟩; have l := (cmp s).trans (projection s x h).1
    rw [show d s + 2 * x - M=0 by dsimp [d]; linarith only [balance], abs_zero] at l
    dsimp [loss] at l; exact sub_nonpos.mp ((le_max_right ..).trans l)
  · intro affordable; refine ⟨S, cash S, box S, ?_⟩
    have z := (projection S (cash S) (box S)).2.2 rfl
    rw [← eq, max_eq_left (sub_nonpos.mpr affordable), abs_eq_zero] at z
    dsimp [d] at z; linarith only [z]
  · intro s x hx; dsimp [gainsProduct]; apply mul_nonneg
    · exact add_nonneg (sum_nonneg (fun i _ => nonneg i)) hx.1
    · have sub := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => nonneg i)
      linarith only [sub, hx.2]

end MathlibExt.GameTheory.IndivisibleBalancingPot
