/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Tactic

/-! # The cash needed to separate indivisible legs of a barter agreement -/

@[expose] public section
namespace MathlibExt.GameTheory.PartialBarterCash
open Finset

/-- **First party's gain from a package before any cash transfer.** There are $n$
regular indivisible exchanges labeled from zero, and one anchor exchange. Each leg
gives both parties one baseline unit. In addition regular leg $i$ moves $(n+1)2^i$
units of value from the second party to the first; the anchor reverses the sum of
all those movements. Thus the two parties gain two units jointly per leg. For regular
subset $S$ and a Boolean anchor choice the second party gets the complementary gain.
The transfer is measured in signed whole units and neither party must lose overall.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares standalone
and joint payoffs. The barter legs and cash requirement are specified here. -/
def gain (n : ℕ) (S : Finset ℕ) (anchor : Bool) : ℤ :=
  (S.card + anchor.toNat : ℕ) + (n + 1 : ℕ)*
    ((∑ i ∈ S, (2:ℤ) ^ i) - if anchor then ∑ i ∈ range n, (2:ℤ) ^ i else 0)

/-- **Intermediate barter packages can require cash even when the whole package does not.**
For $n≥1$ regular legs and the anchor, doing everything gives both parties positive
gains without any transfer. Fix any partial size $1≤k≤n$. Choose any $k$ distinct
legs and any signed integer transfer making both parties weakly better off. The least
possible transfer magnitude is $(n+1)(2^m-1)-k$, where $m$ is the smaller of $k$ and
$n+1-k$. The optimum ranges over deals with and without the anchor and over either
transfer direction. In particular packages near half the available size require
exponentially more liquidity than the zero needed for the complete exchange.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns agreement
over joint value. The size-specific minimum transfer is established here. -/
theorem minimum (n k : ℕ) (size : 0 < k ∧ k ≤ n) :
    let m := min k (n + 1 - k); let B : ℤ := n + 1
    let ok := fun (S : Finset ℕ) (a : Bool) (t : ℤ) => S ⊆ range n ∧ S.card + a.toNat=k ∧
      0≤gain n S a + t ∧ 0≤2 * (k:ℤ) - gain n S a - t
    gain n (range n) true=n + 1 ∧ 0<(n:ℤ) + 1 ∧
      IsLeast {d : ℤ | ∃ S a t, ok S a t ∧ |t|=d} (B * ((2:ℤ) ^ m - 1) - k) := by
  classical
  intro m B ok
  let W := fun S : Finset ℕ => ∑ i ∈ S, (2:ℤ) ^ i
  have pref (j : ℕ) : W (range j)=2 ^ j - 1 := by
    induction j with
    | zero => simp [W]
    | succ j ih => dsimp [W] at ih ⊢; rw [sum_range_succ, ih, pow_succ]; ring
  have cheapest (S : Finset ℕ) : (2:ℤ) ^ S.card - 1≤W S := by
    induction S using induction_on_max with
    | empty => simp [W]
    | insert a S maximal ih =>
      have ne : a ∉ S := fun h => (maximal _ h).false
      have h := card_le_card (show S ⊆ range a from fun i hi => mem_range.mpr (maximal i hi))
      rw [card_range] at h; have z := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) h
      dsimp [W] at ih ⊢; rw [sum_insert ne, card_insert_of_notMem ne, pow_succ]; omega
  have neg S (sub : S ⊆ range n) : gain n S true=(S.card:ℤ) + 1 - B * W (range n \ S) := by
    have e := sum_sdiff sub (f := fun i => (2:ℤ) ^ i)
    dsimp [gain, W, B]; linear_combination (n + 1:ℤ) * e
  have plus S : gain n S false=(S.card:ℤ) + B * W S := by simp [gain, W, B]
  have bp : 0<B := by dsimp [B]; positivity
  have mn : 0<m := lt_min size.1 (by omega)
  have lb : 0≤B * ((2:ℤ) ^ m - 1) - k := by
    have z := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 1 ≤ m by omega)
    have kn : (k:ℤ)≤n := by exact_mod_cast size.2
    dsimp [B]; nlinarith only [mul_nonneg bp.le (show 0≤(2:ℤ) ^ m - 2 by simpa using z), kn]
  refine ⟨?_, bp, ?_, ?_⟩
  · rw [neg _ (Subset.rfl)]; simp [W]
  · rcases le_or_gt k (n + 1 - k) with left|right
    · let S := range k; have sub : S ⊆ range n := range_mono size.2
      have c : S.card=k := card_range _
      have wm : W S=2 ^ m - 1 := by rw [show m=k from min_eq_left left]; exact pref k
      refine ⟨S, false,-(B * ((2:ℤ) ^ m - 1) - k),⟨sub, by simp [c], ?_, ?_⟩,
        by rw [abs_neg, abs_of_nonneg lb]⟩ <;>
        rw [plus, c, wm] <;> have nn : (0:ℤ) ≤ k := Nat.cast_nonneg _ <;> omega
    · have eq : m=n + 1 - k := min_eq_right right.le
      have lim : m≤n := by omega
      let S := range n \ range m; have incl : S ⊆ range n := sdiff_subset ..
      have sub : range m ⊆ range n := range_mono lim
      have c : S.card + 1=k := by
        dsimp [S]; rw [card_sdiff_of_subset sub, card_range, card_range]; omega
      have cm : (S.card:ℤ) + 1=k := by exact_mod_cast c
      have rev : range n \ S=range m := by ext i; simp [S]; omega
      refine ⟨S, true, B * ((2:ℤ) ^ m - 1) - k,⟨incl, by simpa using c, ?_, ?_⟩,
        abs_of_nonneg lb⟩ <;>
        rw [neg _ incl, rev, pref, cm] <;> have nn : (0:ℤ) ≤ k := Nat.cast_nonneg _ <;> omega
  · rintro d ⟨S, a, t,⟨sub, c, one, two⟩, rfl⟩; cases a
    · simp only [Bool.toNat_false, Nat.add_zero] at c; rw [plus, c] at two
      have z := cheapest S; rw [c] at z
      have mono := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (min_le_left k (n + 1 - k))
      have b := mul_le_mul_of_nonneg_left (show (2:ℤ) ^ m - 1≤W S by dsimp [m]; omega) bp.le
      linarith only [b, two, neg_le_abs t]
    · simp only [Bool.toNat_true] at c; rw [neg _ sub] at one
      have cm : (S.card:ℤ) + 1=k := by exact_mod_cast c
      rw [cm] at one; have u := cheapest (range n \ S)
      rw [card_sdiff_of_subset sub, card_range] at u
      have mono := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show m≤n - S.card by dsimp [m]; omega)
      have b := mul_le_mul_of_nonneg_left (show (2:ℤ) ^ m - 1≤W (range n \ S) by omega) bp.le
      linarith only [one, b, le_abs_self t]

end MathlibExt.GameTheory.PartialBarterCash
