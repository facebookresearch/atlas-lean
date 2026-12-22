/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Implementing the whole discrete demand ladder within a posted price band -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CurvatureChargeDemand

/-- **Net utility of a whole-quantity order under a two-coefficient tariff.** A buyer
gets gross value $V_j$ for an order of $j$ units and pays $p j+c j^2$. Quantity zero
is permitted; the buyer picks only whole quantities through a fixed capacity. The
linear price is posted from an allowed real interval. The quadratic coefficient may
be positive or negative, representing either an increasing charge or a rebate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
payoffs. The whole-quantity orders and tariff instruments are specified here. -/
def utility (V : ℕ → ℝ) (p c : ℝ) (j : ℕ) := V j - p * j - c * (j : ℝ) ^ 2

/-- **Protecting both ends of a demand ladder restricts tariff curvature on both sides.**
Fix capacity $n+1$ for any nonnegative integer $n$, arbitrary real gross values,
a nonempty closed band $[L,H]$ of linear prices, and a real curvature $c$. Every
quantity can be optimal at some allowed price, with ties counting, precisely under
three tests. The first gross increment minus $c$ is at most $H$. The last increment
minus $(2n+1)c$ is at least $L$. Every increase between successive gross increments
is at most $2c$. Thus a charge that removes gaps at interior orders can itself make
the full order impossible to support. Different orders can use different prices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the unilateral
comparison. The bounded-price support criterion is derived here. -/
theorem complete (n : ℕ) (V : ℕ → ℝ) (c L H : ℝ) (band : L ≤ H) :
    let g := fun i : ℕ => V (i + 1) - V i
    (∀ j≤n + 1,∃ p ∈ Set.Icc L H,∀ i≤n + 1, utility V p c i≤utility V p c j) ↔
      g 0 - c≤H ∧ L≤g n - (2 * (n : ℝ) + 1) * c ∧ ∀ i<n, g (i + 1) - g i≤2 * c := by
  intro g; let d := fun i : ℕ => g i - (2 * (i : ℝ) + 1) * c
  have step p i : utility V p c (i + 1) - utility V p c i=d i - p := by
    dsimp [utility, d, g]; push_cast; ring
  have dec i : d (i + 1)≤d i ↔ g (i + 1) - g i≤2 * c := by
    dsimp [d]; push_cast; constructor <;> intro h <;> linarith only [h]
  constructor
  · intro all; obtain ⟨p, hp, b⟩ := all 0 (by omega)
    obtain ⟨q, hq, e⟩ := all (n + 1) le_rfl
    have d0 := step p 0; dsimp [d] at d0; norm_num at d0
    refine ⟨by linarith only [b 1 (by omega), hp.2, d0], ?_, ?_⟩
    · change L≤d n; linarith only [e n (by omega), hq.1, step q n]
    · intro i hi; obtain ⟨x, _, win⟩ := all (i + 1) (by omega); apply (dec i).1
      linarith only [win i (by omega), win (i + 1 + 1) (by omega), step x i, step x (i + 1)]
  · rintro ⟨hi, lo, curv⟩
    have decreasing i j (ij : i≤j) (jn : j≤n) : d j≤d i := by
      have chain k (hk : i + k≤n) : d (i + k)≤d i := by
        induction k with
        | zero => simp
        | succ k ih => exact ((dec _).2 (curv (i + k) (by omega))).trans (ih (by omega))
      have z : i + (j - i)=j := by omega
      simpa only [z] using chain (j - i) (by omega)
    have dh : d 0≤H := by simpa [d] using hi
    intro j hj; let q := if j=n + 1 then L else d j
    have left i (ij : i < j) : q≤d i := by
      dsimp [q]; split_ifs with e
      · exact lo.trans (decreasing i n (by omega) le_rfl)
      · exact decreasing i j ij.le (by omega)
    have right i (ji : j ≤ i) (lim : i≤n) : d i≤q := by
      dsimp [q]; rw [ite_eq_right (by omega)]; exact decreasing j i ji lim
    have allowed : q ∈ Set.Icc L H := by
      dsimp [q]; split_ifs with e
      · exact ⟨le_rfl, band⟩
      · exact ⟨lo.trans (decreasing j n (by omega) le_rfl),
          (decreasing 0 j (by omega) (by omega)).trans dh⟩
    refine ⟨q, allowed, ?_⟩; intro i lim; rcases le_or_gt i j with le|lt
    · have chain k (hk : i + k≤j) : utility V q c i≤utility V q c (i + k) := by
        induction k with
        | zero => simp
        | succ k ih =>
          apply (ih (by omega)).trans; change utility V q c (i + k)≤utility V q c ((i + k) + 1)
          linarith only [step q (i + k), left (i + k) (by omega)]
      have z : i + (j - i)=j := by omega
      simpa only [z] using chain (j - i) (by omega)
    · have chain k (hk : j + k≤n + 1) : utility V q c (j + k)≤utility V q c j := by
        induction k with
        | zero => simp
        | succ k ih =>
          apply le_trans _ (ih (by omega)); change utility V q c ((j + k) + 1)≤utility V q c (j + k)
          linarith only [step q (j + k), right (j + k) (by omega) (by omega)]
      have z : j + (i - j)=i := by omega
      simpa only [z] using chain (i - j) (by omega)

end MathlibExt.GameTheory.CurvatureChargeDemand
