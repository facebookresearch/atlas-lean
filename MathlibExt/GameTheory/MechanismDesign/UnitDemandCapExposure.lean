/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Exposure from bidding independently for substitutes -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UnitDemandCapExposure
open Finset

/-- **Profit on independent threshold bids for goods that are perfect substitutes.**
There are finitely many goods. The buyer values any nonempty bundle at one, irrespective of its
size. At price $p_i$
it must take and pay for item $i$ whenever $p_i≤b_i$. An equality is a purchase. Bid
caps are committed simultaneously; it is not possible to cancel later wins after the
first. The informed comparator may instead take one chosen good or buy nothing.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, describes an
auction threshold. The cross-auction commitment and unit-demand payoff are defined here. -/
def net {I : Type*} [Fintype I] (b p : I → ℝ) :=
  (if ∃ i, p i≤b i then (1 : ℝ) else 0)-∑ i, if p i≤b i then p i else 0

/-- **Protecting against all simultaneous exposures has a unique minimax cap vector.**
With $n≥2$ goods, caps lie in $[0,1]$ and clearing prices may be any nonnegative reals.
A regret budget $e$ works exactly when each cap is at least $1-e$ and the sum of all
other caps is at most $e$, for every excluded item. The least budget is $1-1/n$ and
only the uniform cap $1/n$ per auction attains it. In particular adding substitute
opportunities can drive the least achievable worst-case shortfall arbitrarily close
to the full unit value, despite the availability of an informed single purchase.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, concerns threshold
sales. The regret budget and the forced simultaneous bids are proved here. -/
theorem exposure (n : ℕ) (many : 2 ≤ n) :
    let cap := (1 : ℝ) / n
    let protects := fun (b : Fin n → ℝ) e => ∀ p : Fin n → ℝ, (∀ i, 0≤p i) →
      0≤net b p + e ∧ ∀ j, 1 - p j≤net b p + e
    (∀ b : Fin n → ℝ, (∀ i, b i ∈ Set.Icc 0 1) → ∀ e, protects b e ↔
      ∀ j, 1 - b j≤e ∧ (∑ i ∈ univ.erase j, b i)≤e) ∧
      (∀ b : Fin n → ℝ, (∀ i, b i ∈ Set.Icc 0 1) → ∀ e, protects b e → 1 - cap≤e) ∧
      ∀ b : Fin n → ℝ, (∀ i, b i ∈ Set.Icc 0 1) → (protects b (1 - cap) ↔ b=fun _ => cap) := by
  intro cap protects; classical
  let zero : Fin n := ⟨0, by omega⟩
  have nr : 0<(n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have id : (n : ℝ) * cap=1 := by dsimp [cap]; field_simp
  have rule b (box : ∀ i, b i ∈ Set.Icc 0 1) e : protects b e ↔
      ∀ j, 1 - b j≤e ∧ (∑ i ∈ univ.erase j, b i)≤e := by
    constructor
    · intro h j; constructor
      · by_contra! short; let gap := (1 - b j - e) / 2; have pos : 0<gap := by dsimp [gap]; linarith
        let p := fun i => b i + gap; have none i : ¬p i≤b i := by dsimp [p]; linarith
        have x := (h p (fun i => add_nonneg (box i).1 pos.le)).2 j
        simp [net, none] at x; dsimp [p, gap] at x; linarith
      · have x := (h b (fun i => (box i).1)).2 j; have ex : ∃ i, b i≤b i := ⟨j, le_rfl⟩
        unfold net at x; rw [ite_eq_left ex] at x; simp only [le_refl, ite_true] at x
        linarith only [x, sum_erase_add _ b (mem_univ j)]
    · intro h p pos; by_cases ex : ∃ i, p i≤b i
      · let g := fun i => if p i≤b i then p i else 0
        have bound j : (∑ i, g i) ≤ e + g j := by
          rw [← sum_erase_add _ g (mem_univ j)]; apply add_le_add_left
          apply le_trans _ (h j).2; apply sum_le_sum; intro i _
          dsimp [g]; split_ifs <;> grind [(box i).1]
        have gp j : g j≤p j := by dsimp [g]; split_ifs <;> grind [pos j]
        have cost : g zero≤1 := by dsimp [g]; split_ifs <;> grind [(box zero).2]
        simp only [net, ex, ite_true]; change 0≤1 - (∑ i, g i) + e ∧ ∀ j, 1 - p j≤1 - (∑ i, g i) + e
        exact ⟨by linarith only [bound zero, cost], fun j => by linarith only [bound j, gp j]⟩
      · have miss i : ¬p i≤b i := fun z => ex ⟨i, z⟩
        unfold net; rw [ite_eq_right ex]
        simp only [miss, ite_false, sum_const_zero, sub_zero, zero_add]
        exact ⟨by linarith only [(h zero).1, (box zero).2],
          fun j => by linarith only [(h j).1, miss j]⟩
  have count j : ((univ.erase j : Finset (Fin n)).card : ℝ)=(n : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega)]; norm_num
  refine ⟨rule, ?_, ?_⟩
  · intro b box e safe; have H := (rule _ box _).1 safe
    have L : (∑ _i ∈ univ.erase zero, (1 - e)) ≤ ∑ i ∈ univ.erase zero, b i :=
      sum_le_sum fun i _ => by linarith only [(H i).1]
    rw [sum_const, nsmul_eq_mul, count] at L
    apply le_of_mul_le_mul_left (a := (n : ℝ)) _ nr; linarith only [id, L, (H zero).2]
  · intro b box; rw [rule _ box]; constructor
    · intro H; funext i; have lo j : cap≤b j := by linarith only [(H j).1]
      by_contra ne; have less := lt_of_le_of_ne (lo i) (Ne.symm ne)
      let j : Fin n := if i.val=0 then ⟨1, by omega⟩ else zero
      have diff : i≠j := by
        dsimp [j, zero]; split_ifs <;> intro eq <;> have := congrArg Fin.val eq <;> grind
      have z := sum_lt_sum (s := univ.erase j) (f := fun _ => cap) (g := b)
        (fun u _ => lo u) ⟨i, mem_erase.mpr ⟨diff, mem_univ _⟩, less⟩
      rw [sum_const, nsmul_eq_mul, count] at z; linarith only [id, z, (H j).2]
    · rintro rfl j; refine ⟨le_rfl, ?_⟩; rw [sum_const, nsmul_eq_mul, count]; linarith only [id]

end MathlibExt.GameTheory.UnitDemandCapExposure
