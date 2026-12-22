/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Two allowed returns with the same regulated profit and opposite input bias -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AllowedReturnBias

/-- **Feasible input mix for a regulated service.** Capital $x$ and labor $y$ must be
positive and produce at least one unit ($xy≥1$). Labor is reimbursed at its cost; the
allowed return on capital is $s$ while its actual unit cost is one. The allowed bill
$y+sx$ cannot exceed $P$. The operator therefore maximizes $(s-1)x$ among the feasible
input pairs. Labor and capital have identical real unit costs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares choices
by their payoffs. The production constraint and allowed-return policy are defined here. -/
def feasible (P s x y : ℝ) := 0<x ∧ 0<y ∧ 1≤x * y ∧ y + s * x≤P

/-- **Increasing the allowed return can hide a switch from excess to deficient capital.**
For any $1<K<P/2$ one rate supports exactly $(K,1/K)$ and another, higher rate exactly
$(1/K,K)$. Both exceed the unit financing cost and give exactly the same strictly positive
profit. At the intervening rate $P-1$ the unique mix is $(1,1)$ and profit is strictly
larger. Thus equal owner profits do not identify which side of the efficient mix the
firm is on, and a higher permitted rate need not translate into greater capital use.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
incentives. The inverse rate design and opposite input biases are derived here. -/
theorem rates (P K : ℝ) (high : 1 < K) (room : 2 * K < P) :
    let s := fun k : ℝ => (P - 1 / k) / k
    let best := fun r x y => feasible P r x y ∧ ∀ u v, feasible P r u v → (r - 1) * u≤(r - 1) * x
    let lo := s K; let hi := s (1 / K)
    1<lo ∧ lo<P - 1 ∧ P - 1<hi ∧ (lo - 1) * K=(hi - 1) * (1 / K) ∧ 0<(lo - 1) * K ∧
      (lo - 1) * K<P - 2 ∧
      ∀ x y, (best lo x y ↔ x=K ∧ y=1 / K) ∧ (best (P - 1) x y ↔ x=1 ∧ y=1) ∧
        (best hi x y ↔ x=1 / K ∧ y=K) := by
  intro s best lo hi
  have kp : 0<K := lt_trans zero_lt_one high
  have inv := one_div_pos.mpr kp; have unit : 1 / K<1 := (div_lt_one kp).2 high
  have id k (pk : 0<k) : s k * k=P - 1 / k := div_mul_cancel₀ _ pk.ne'
  have reciprocal : 1 / (1 / K)=K := by simp
  have ss : 1<s K := (lt_div_iff₀ kp).2 (by linarith only [room, unit, high])
  have one : s 1=P - 1 := by simp [s]
  have before : lo<P - 1 := by
    apply (div_lt_iff₀ kp).2
    have a := mul_pos (sub_pos.mpr high) (show 0<P - 1 - 1 / K by linarith)
    have e := one_div_mul_cancel kp.ne'; nlinarith only [a, e]
  have after : P - 1<hi := by
    apply (lt_div_iff₀ inv).2; rw [reciprocal]
    have a := mul_pos (sub_pos.mpr unit) (show 0<P - 1 - K by linarith)
    have e := one_div_mul_cancel kp.ne'; nlinarith only [a, e]
  have solve k (pk : 0<k) (sur : 1 / k + 1 / k<P) (sr : 1<s k) x y :
      best (s k) x y ↔ x=k ∧ y=1 / k := by
    have eq := id k pk; have ik := one_div_mul_cancel pk.ne'
    have box : feasible P (s k) k (1 / k) := ⟨pk, one_div_pos.mpr pk, by linarith only [ik],
      by linarith only [eq]⟩
    have bound u v (h : feasible P (s k) u v) : u≤k := by
      by_contra! more; have a := mul_le_mul_of_nonneg_right h.2.2.2 h.1.le
      have b := mul_lt_mul_of_pos_left more (show 0<s k by linarith only [sr])
      have c := mul_pos (sub_pos.mpr more) (show 0<s k * u - 1 / k by linarith only [eq, b, sur])
      nlinarith only [a, c, h.2.2.1, ik, congrArg (·*u) eq]
    constructor
    · intro h; have uk := bound x y h.1
      have ku := (mul_le_mul_iff_right₀ (sub_pos.mpr sr)).1 (h.2 _ _ box)
      have hit := le_antisymm uk ku; subst x; refine ⟨rfl, le_antisymm ?_ ?_⟩
      · linarith only [eq, h.1.2.2.2]
      · apply (div_le_iff₀ pk).2; linarith only [h.1.2.2.1]
    · rintro ⟨rfl, rfl⟩; exact ⟨box, fun u v hv => mul_le_mul_of_nonneg_left (bound u v hv)
        (sub_nonneg.mpr sr.le)⟩
  have first := id K kp; have last := id (1 / K) inv; rw [reciprocal] at last
  refine ⟨ss, before, after, by dsimp [lo, hi]; linarith only [first, last],
    mul_pos (sub_pos.mpr ss) kp, ?_, ?_⟩
  · dsimp [lo]; have e := one_div_mul_cancel kp.ne'
    nlinarith only [first, e, mul_pos (sub_pos.mpr high) (sub_pos.mpr unit)]
  · intro x y; refine ⟨solve K kp (by linarith only [room, unit, high]) ss x y, ?_, ?_⟩
    · rw [← one]; simpa using solve 1 zero_lt_one (by norm_num; linarith)
          (by rw [one]; linarith) x y
    · change best (s (1 / K)) x y ↔ _
      rw [solve (1 / K) inv (by rw [reciprocal]; linarith only [room])
        ((ss.trans before).trans after), reciprocal]

end MathlibExt.GameTheory.AllowedReturnBias
