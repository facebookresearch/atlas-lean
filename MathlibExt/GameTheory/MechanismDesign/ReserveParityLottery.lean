/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Choosing an auction reserve with unresolved joint participation -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ReserveParityLottery
open Finset

/-- **Receipts in a two-bid-level auction batch.** Every sale has at least two bids.
For public levels $0<L<H$ the reserve $r$ is in $[L,H]$. There are $a$ sales with no
high bidder, $b$ with one, and $k$ with two or more. All counts are nonnegative
integers. A low-only sale clears at $L$ exactly when the reserve is $L$; a sole high
bidder pays the reserve, and two high bidders bring $H$ regardless of the reserve.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, specifies a reserve
sale. The two-level archive and the available reserve choices are specified here. -/
def receipts (L H : ℝ) (a b k : ℕ) (r : ℝ) :=
  (if r=L then a * L else 0) + b * r + k * H

/-- **Only an endpoint lottery attains the least worst reserve shortfall.** Given
$0<L<H$, one candidate batch has a positive count $a$ of low-only sales and no
single-high sales. The other has a positive count $b$ of single-high sales and no
low-only sales. Their counts of multiple-high sales are arbitrary. Choose any finite
reserve lottery before learning the batch, with nonnegative weights adding to one
and reserve in $[L,H]$ at each state. Benchmark the first batch at $L$ and the second
at $H$. Write $A=aL$, $B=b(H-L)$. The worst expected shortfall is at least $AB/(A+B)$,
with equality exactly for lotteries putting mass $B/(A+B)$ on $H$ and all remaining
mass on $L$. Both masses are positive. Thus neither a fixed reserve nor positive mass
in the interior attains the guarantee. No distribution over batches is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, compares bids with
a reserve. The archive-robust choice and its necessary support are derived here. -/
theorem policy (L H : ℝ) (levels : 0 < L ∧ L < H) (a b k m : ℕ) (pop : 0 < a ∧ 0 < b) :
    let A := (a : ℝ) * L; let B := (b : ℝ) * (H - L); let q := B / (A + B); let G := A * q
    let X := fun r => receipts L H a 0 k L - receipts L H a 0 k r
    let Y := fun r => receipts L H 0 b m H - receipts L H 0 b m r
    0<q ∧ q<1 ∧ (∀ {I : Type} [Fintype I] (p r : I → ℝ),
      (∀ i, 0≤p i ∧ r i ∈ Set.Icc L H) → (∑ i, p i)=1 →
      let R := max (∑ i, p i * X (r i)) (∑ i, p i * Y (r i))
      G≤R ∧ (R=G ↔ (∀ i, 0<p i → r i=L ∨ r i=H) ∧ (∑ i, if r i=H then p i else 0)=q)) ∧
      (1 - q) * X L + q * X H=G ∧ (1 - q) * Y L + q * Y H=G := by
  classical
  intro A B q G X Y
  have ap : 0<A := mul_pos (by exact_mod_cast pop.1) levels.1
  have bn : (0 : ℝ)<b := by exact_mod_cast pop.2
  have bp : 0<B := mul_pos bn (sub_pos.mpr levels.2); have den := add_pos ap bp
  have qp : 0<q := div_pos bp den; have ql : q<1 := (div_lt_one den).2 (by linarith)
  have equal : B * (1 - q)=G := by dsimp [G, q]; field_simp; ring
  have xx r : X r=if r=L then 0 else A := by
    dsimp [X, receipts, A]; simp only [ite_true, eq_self]; split_ifs <;> ring
  have yy r : Y r=(b : ℝ) * (H - r) := by dsimp [Y, receipts]; split_ifs <;> ring
  refine ⟨qp, ql, ?_, ?_, ?_⟩
  · intro I _ p r ok norm R
    let t := ∑ i, if r i=L then 0 else p i
    let bad := fun i => if r i=L then 0 else p i * (b : ℝ) * (H - r i)
    have non i : 0≤bad i := by dsimp [bad]; split_ifs <;> first | exact le_rfl |
        exact mul_nonneg (mul_nonneg (ok i).1 bn.le) (sub_nonneg.mpr (ok i).2.2)
    have Xsum : (∑ i, p i * X (r i))=A * t := by
      dsimp [t]; rw [mul_sum]; apply sum_congr rfl; intro i _; rw [xx]; split_ifs <;> ring
    have Ysum : (∑ i, p i * Y (r i))=B * (1 - t)+∑ i, bad i := by
      rw [← norm, mul_sub, mul_sum]; dsimp [t]; rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl; intro i _; rw [yy]; dsimp [bad, B]; split_ifs with h
      · rw [h]; ring
      · ring
    have ub : A * t≤R ∧ B * (1 - t) + (∑ i, bad i)≤R := by
      dsimp [R]; rw [Xsum, Ysum]; exact ⟨le_max_left .., le_max_right ..⟩
    have ns := sum_nonneg (s := univ) (fun i _ => non i)
    have bound : G≤R := by
      rcases le_or_gt q t with lo|hi
      · exact (mul_le_mul_of_nonneg_left lo ap.le).trans ub.1
      · nlinarith only [equal, ub.2, ns, mul_pos bp (sub_pos.mpr hi)]
    have same (side : ∀ i, 0<p i → r i=L ∨ r i=H) : (∑ i, if r i=H then p i else 0)=t := by
      apply sum_congr rfl; intro i _; by_cases z : p i=0
      · simp [z]
      · rcases side i (lt_of_le_of_ne (ok i).1 (Ne.symm z)) with h | h <;>
          simp [h, levels.2.ne, levels.2.ne']
    refine ⟨bound, ?_, ?_⟩
    · intro eq; have tq : t=q := by
        rcases lt_trichotomy t q with l|e|h
        · exfalso; nlinarith only [eq, ub.2, ns, equal, mul_pos bp (sub_pos.mpr l)]
        · exact e
        · exfalso; change R=A * q at eq; nlinarith only [eq, ub.1, mul_pos ap (sub_pos.mpr h)]
      have z : (∑ i, bad i)=0 := by rw [tq, equal, eq] at ub; linarith only [ub.2, ns]
      have side i (live : 0<p i) : r i=L ∨ r i=H := by
        by_cases low : r i=L
        · exact Or.inl low
        · right; by_contra high; have g := lt_of_le_of_ne (ok i).2.2 high
          have big : 0<bad i := by
            dsimp [bad]; rw [ite_eq_right low]; exact mul_pos (mul_pos live bn) (sub_pos.mpr g)
          have v := single_le_sum (s := univ) (fun j _ => non j) (mem_univ i)
          linarith only [big, v, z]
      exact ⟨side, (same side).trans tq⟩
    · rintro ⟨side, qH⟩; have tq := (same side).symm.trans qH; have bz i : bad i=0 := by
        by_cases z : p i=0
        · simp [bad, z]
        · rcases side i (lt_of_le_of_ne (ok i).1 (Ne.symm z)) with v|v <;> simp [bad, v]
      dsimp [R]; rw [Xsum, Ysum, tq, equal]; simp [bz, G]
  · rw [xx, xx]; simp [levels.2.ne', G, mul_comm]
  · rw [yy, yy]; dsimp [B] at equal; linear_combination equal

end MathlibExt.GameTheory.ReserveParityLottery
