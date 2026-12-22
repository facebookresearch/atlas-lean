/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # A swing adjustment that rules out self-supporting fund redemptions -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RedemptionSwingCutoff
open Finset

/-- **Incremental value of selling or holding one fund unit.** Each active holder owns
one unit, values immediate cash at $v$ above its undiluted value, and causes liquidation
cost $c$ on sale. A redeemer pays fraction $a$ of its cost. Remaining shares absorb the
uncollected cost. Given $k$ redemptions by others, selling yields $v-ac$ and holding
loses $(1-a)ck/(N-k)$. Here $N$ counts active and permanently invested units combined,
so there is a positive denominator even if every active holder sells.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares deviations.
The two redemption choices under partial swing pricing are defined here. -/
def payoff (N c a v : ℝ) (k : ℕ) (redeem : Bool) :=
  if redeem then v - a * c else -(1 - a) * c * k / (N - k)

/-- **Sharp cutoff for eliminating every positive-redemption equilibrium.** Let $c>0$,
let $N$ exceed the number of active investors in a finite nonempty pool, and suppose each
liquidity benefit $v_i<c$. Define $h_i(k)=((N-k)v_i+ck)/(cN)$. For each nonempty proposed
selling group take its smallest $h_i(|S|-1)$ over members, where the count excludes the
member itself. Let $T$ be the greatest of these group numbers. For $a∈[0,1]$ an equilibrium
with some redemptions exists exactly when $a≤T$, including at equality. No redemption
is an equilibrium precisely when every $v_i≤ac$. If all benefit numbers are negative
the cutoff may be negative. Ties are weak, sale decisions are simultaneous, and every
redemption destroys strictly more resources than its holder's private liquidity benefit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, describes individual
best responses. The swing cutoff and existence of a run are proved here. -/
theorem cutoff {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] (N c : ℝ) (v : I → ℝ)
    (permanent : (Fintype.card I : ℝ) < N) (charge : 0 < c) (waste : ∀ i, v i < c) :
    let h := fun i (k : ℕ) => ((N - k) * v i + c * k) / (c * N)
    let U := (univ : Finset (Finset I)).filter (fun S => Finset.Nonempty S)
    let rate := fun S : Finset I =>
      if hs : S.Nonempty then S.inf' hs (fun i => h i (S.card - 1)) else 0
    let E := fun a (S : Finset I) => ∀ i, let k := if i ∈ S then S.card - 1 else S.card
      if i ∈ S then payoff N c a (v i) k false ≤ payoff N c a (v i) k true
      else payoff N c a (v i) k true ≤ payoff N c a (v i) k false
    ∃ T, (∃ S ∈ U, rate S=T) ∧ (∀ S ∈ U, rate S ≤ T) ∧ T < 1 ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1,
      (E a ∅ ↔ ∀ i, v i ≤ a * c) ∧ ((∃ S, S.Nonempty ∧ E a S) ↔ a ≤ T) := by
  classical
  intro h U rate E
  have npos : 0 < N := lt_trans (by exact_mod_cast Fintype.card_pos (α := I)) permanent
  have den := mul_pos charge npos
  have full (i : I) (k : ℕ) (small : (k : ℝ) < N) : h i k < 1 := (div_lt_one den).2 (by
    nlinarith only [mul_pos (sub_pos.mpr small) (sub_pos.mpr (waste i))])
  have mono i : Monotone (h i) := by
    intro j k jk; apply div_le_div_of_nonneg_right _ den.le
    have t : (j : ℝ) ≤ k := by exact_mod_cast jk
    nlinarith only [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr (waste i).le)]
  have small (S : Finset I) : (S.card : ℝ) < N :=
      lt_of_le_of_lt (by exact_mod_cast card_le_univ S) permanent
  have eq (a : ℝ) (S : Finset I) :
      E a S ↔ (∀ i ∈ S, a ≤ h i (S.card - 1)) ∧ (∀ i ∉ S, h i S.card ≤ a) := by
    have test i (k : ℕ) (hk : (k : ℝ) < N) :
        (payoff N c a (v i) k false ≤ payoff N c a (v i) k true ↔ a ≤ h i k) ∧
        (payoff N c a (v i) k true ≤ payoff N c a (v i) k false ↔ h i k ≤ a) := by
      dsimp [payoff, h]; rw [div_le_iff₀ (sub_pos.mpr hk), le_div_iff₀ (sub_pos.mpr hk),
        div_le_iff₀ den, le_div_iff₀ den]
      constructor <;> constructor <;> intro z <;> linarith only [z]
    have prior : ((S.card - 1 : ℕ) : ℝ) < N :=
      lt_of_le_of_lt (by exact_mod_cast Nat.sub_le S.card 1) (small S)
    constructor
    · intro stable; constructor
      · intro i mem; exact (test _ _ prior).1.1 (by simpa [mem] using stable i)
      · intro i out; exact (test _ _ (small S)).2.1 (by simpa [out] using stable i)
    · rintro ⟨yes, no⟩ i; by_cases mem : i ∈ S
      · simpa only [mem, ite_true] using (test i _ prior).1.2 (yes i mem)
      · simpa only [mem, ite_false] using (test i _ (small S)).2.2 (no i mem)
  have un : U.Nonempty := by
    let i : I := Classical.choice inferInstance
    exact ⟨{i}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty i⟩⟩
  let T := U.sup' un rate
  obtain ⟨S, mem, big⟩ := exists_mem_eq_sup' un rate
  have nonS : S.Nonempty := (mem_filter.mp mem).2
  have limit : T < 1 := by
    obtain ⟨i, inside⟩ := nonS.exists_mem
    rw [show T=rate S from big]; dsimp [rate]; rw [dite_eq_left nonS]
    exact lt_of_le_of_lt (inf'_le _ inside)
      (full _ _ (lt_of_le_of_lt (by exact_mod_cast Nat.sub_le S.card 1) (small S)))
  refine ⟨T,⟨S, mem, big.symm⟩, fun _ m => le_sup' rate m, limit, ?_⟩; intro a _
  constructor
  · dsimp [E, payoff]; simp
  · constructor
    · rintro ⟨A, nn, st⟩; apply le_trans _ (le_sup' rate (mem_filter.mpr ⟨mem_univ A, nn⟩))
      dsimp [rate]; rw [dite_eq_left nn]; exact (le_inf'_iff ..).2 (eq a A |>.1 st).1
    · intro feasible; have inside : ∀ i ∈ S, a ≤ h i (S.card - 1) := by
        rw [show T=rate S from big] at feasible; dsimp [rate] at feasible
        rw [dite_eq_left nonS, le_inf'_iff] at feasible; exact feasible
      let A := U.filter (fun X => ∀ i ∈ X, a ≤ h i (X.card - 1))
      obtain ⟨B, good, maximal⟩ := exists_max_image A card ⟨S, mem_filter.mpr ⟨mem, inside⟩⟩
      obtain ⟨bu, safe⟩ := mem_filter.mp good
      refine ⟨B, (mem_filter.mp bu).2, (eq a B).2 ⟨safe, ?_⟩⟩; intro i out; by_contra! high
      have sz := card_insert_of_notMem out
      have possible : insert i B ∈ A := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, insert_nonempty ..⟩, ?_⟩; intro j jmem
        rw [sz, Nat.add_sub_cancel]; rcases mem_insert.mp jmem with rfl|old
        · exact high.le
        · exact (safe _ old).trans (mono _ (Nat.sub_le _ _))
      have inc := maximal _ possible; omega

end MathlibExt.GameTheory.RedemptionSwingCutoff
