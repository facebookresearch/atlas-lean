/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # A fixed collection mandate can select an interval of viable pool sizes -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ReplicatedPeakCore
open Finset

/-- **Stand-alone bill for a pool of two classes of load.** Each first-class customer
consumes one unit in period one and nothing in period two. Each second-class customer
consumes $ρ$ in period two and nothing in period one. A coalition pays the larger of
its period totals. The two classes are disjoint, each indexed by a copy of `Fin n`.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares proposed
shares with coalition alternatives. The peak charges and collection mandate are defined here. -/
def peak (ρ : ℝ) (a b : ℕ) := max (a : ℝ) (ρ * b)

/-- **A fixed off-peak collection target can select any finite window of pool sizes.**
Choose positive integers $k<l$. There is a *single* second-period load $0<ρ<1$ and a
*single* strictly positive total collection mandate $D$, both independent of membership,
with the following property. In a pool with $n>0$ customers in each class, nonnegative
charges summing to the grand peak, collecting at least $D$ from the off-peak class and
satisfying every integer coalition's exit constraint exist exactly for $k≤n≤l$.
Below the window and again above it no schedule works, even if customers in one class
may be charged differently. The endpoints of this window are both attainable.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, tests coalition
claims. The finite viable membership window for a positive revenue mandate is proved here. -/
theorem window (k l : ℕ) (pos : 0 < k) (sep : k < l) :
    ∃ ρ D : ℝ, ρ ∈ Set.Ioo 0 1 ∧ 0<D ∧ ∀ n : ℕ, 0<n →
      ((∃ x y : Fin n → ℝ, (∀ i, 0≤x i ∧ 0≤y i) ∧ (∑ i, x i) + (∑ i, y i)=n ∧ D≤∑ i, y i ∧
          ∀ S T : Finset (Fin n), (∑ i ∈ S, x i) + (∑ j ∈ T, y j)≤peak ρ S.card T.card) ↔
        k≤n ∧ n≤l) := by
  let K : ℝ := k; let L : ℝ := l
  have kp : 1≤K := by dsimp [K]; exact_mod_cast pos
  have kl : K<L := by dsimp [K, L]; exact_mod_cast sep
  let S := K + L; have sp : 1<S := by dsimp [S]; linarith
  have spp : 0<S := by linarith
  let δ := 1 / S; let ρ := 1 - δ; let D := K * L / S
  have δp : 0<δ := one_div_pos.mpr spp
  have rate : ρ ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr ((div_lt_one spp).2 sp), by dsimp [ρ]; linarith⟩
  have dp : 0<D := div_pos (mul_pos (by linarith) (by linarith)) spp
  refine ⟨ρ, D, rate, dp, ?_⟩; intro n live
  have np : (0 : ℝ)<n := by exact_mod_cast live
  have barrier : D≤(n : ℝ) * (1 - n * δ) ↔ k≤n ∧ n≤l := by
    have eq : (D - (n : ℝ) * (1 - n * δ)) * S=((n : ℝ) - K) * (n - L) := by
      dsimp [D, δ]; have nz := spp.ne'; dsimp [S] at nz ⊢; field_simp; ring
    have left : (k≤n) ↔ K≤(n : ℝ) := by dsimp [K]; exact_mod_cast Iff.rfl
    have right : (n≤l) ↔ (n : ℝ)≤L := by dsimp [L]; exact_mod_cast Iff.rfl
    rw [left, right]; constructor
    · intro b; have z := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b) spp.le; rw [eq] at z
      rcases mul_nonpos_iff.mp z with u|v <;> constructor <;> linarith
    · rintro ⟨x, y⟩; have z := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr x) (sub_nonpos.mpr y)
      rw [← eq] at z; by_contra! no; exact (mul_pos (sub_pos.mpr no) spp).not_ge z
  constructor
  · rintro ⟨x, y, _, tot, mand, all⟩; apply barrier.1
    have budget i : (n : ℝ) - x i≤max ((n : ℝ) - 1) (ρ * n) := by
      have z := all (univ.erase i) univ
      simp only [peak, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        Nat.cast_sub (show 1≤n by omega), Nat.cast_one] at z
      linarith only [z, tot, sum_erase_add _ x (mem_univ i)]
    by_cases low : ρ * n≤(n : ℝ) - 1
    · have one i : (1 : ℝ)≤x i := by have z := budget i; rw [max_eq_left low] at z; linarith
      have big := sum_le_sum (s := univ) (fun i _ => one i); simp at big
      linarith only [big, tot, mand, dp]
    · have floor i : (n : ℝ) * δ≤x i := by
        have z := budget i; rw [max_eq_right (le_of_not_ge low)] at z
        dsimp [ρ] at z; linarith only [z]
      have big := sum_le_sum (s := univ) (fun i _ => floor i)
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at big
      linarith only [tot, mand, big]
  · intro size; have roof := barrier.2 size
    let z := D / n; have zp : 0<z := div_pos dp np
    have id : (n : ℝ) * z=D := mul_div_cancel₀ _ np.ne'
    have le : z≤1 - n * δ := (div_le_iff₀ np).2 (by linarith only [roof])
    have xn : 0≤1 - z := by nlinarith only [le, mul_pos np δp]
    refine ⟨fun _ => 1 - z, fun _ => z, fun _ => ⟨xn, zp.le⟩, ?_, ?_, ?_⟩
    · simp
    · simp [id]
    · intro A B; simp only [sum_const, nsmul_eq_mul, peak]; rcases le_or_gt B.card A.card with u|u
      · apply le_trans _ (le_max_left ..); have v : (B.card : ℝ)≤A.card := by exact_mod_cast u
        nlinarith only [mul_le_mul_of_nonneg_right v zp.le]
      · apply le_trans _ (le_max_right ..); have g : (A.card : ℝ) + 1≤B.card := by exact_mod_cast u
        have bn : B.card≤n := by simpa using B.card_le_univ
        have br : (B.card : ℝ)≤n := by exact_mod_cast bn
        dsimp [ρ]; nlinarith only [le, mul_le_mul_of_nonneg_right br δp.le,
          mul_nonneg (show 0≤(B.card : ℝ) - A.card - 1 by linarith) xn]

end MathlibExt.GameTheory.ReplicatedPeakCore
