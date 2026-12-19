/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A second settlement line can arbitrarily reduce compensation capital -/

@[expose] public section
namespace MathlibExt.GameTheory.SecondSettlementLine

/-- **Feasible compensation along a chain of accepting members.** A sponsor sends $B$;
only half arrives at the next member. The member must retain at least one unit for
participation and may send any nonnegative remainder onward. A chain of length zero
needs no payment and accepts any nonnegative budget. Transfers are cash, not IOUs,
and loss occurs on every used hop, including the first one out of the sponsor.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares shares with
individual alternatives. The settlement technology and consent requirements are defined here. -/
def accepts : ℕ → ℝ → Prop
  | 0, B => 0≤B
  | n + 1, B => ∃ z, 0≤z ∧ 1 + z≤B / 2 ∧ accepts n z

/-- **One extra line can cut the required sponsorship budget by an unbounded factor.**
For $2n$ equal claims, allow the sponsor to start two disjoint chains of arbitrary
lengths summing to $2n$, with an arbitrary split of the budget. At the minimum combined
budget both chains must have length $n$. A single line needs exactly $(2^n+1)/2$ times
that minimum, even though the claims, the half-delivery factor and the total physical
obligation are unchanged. The comparison tests feasible cash transfers along both
lines, not just a designated equal split or a particular order of forwarding.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, tests participation
of recipients. The sharp network comparison for compensation is proved here. -/
theorem saving (n : ℕ) (live : 0 < n) :
    let W := fun j : ℕ => 2 * ((2 : ℝ) ^ j - 1)
    let pair := fun i j B => ∃ U V : ℝ, U + V=B ∧ accepts i U ∧ accepts j V
    IsLeast {B | ∃ i j, i + j=2 * n ∧ pair i j B} (2 * W n) ∧
      (∀ i j, i + j=2 * n → (pair i j (2 * W n) ↔ i=n ∧ j=n)) ∧
      (∀ B, accepts (2 * n) B ↔ ((2 : ℝ) ^ n + 1) / 2 * (2 * W n)≤B) ∧ 0<2 * W n := by
  intro W pair
  have non j : 0≤W j := by dsimp [W]; linarith only [one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n := j)]
  have rule j B : accepts j B ↔ W j≤B := by
    induction j generalizing B with
    | zero => simp [accepts, W]
    | succ j ih =>
      change (∃ z : ℝ, 0≤z ∧ 1 + z≤B / 2 ∧ accepts j z) ↔ _
      have id : W (j + 1)=2 * (1 + W j) := by dsimp [W]; rw [pow_succ]; ring
      rw [id]; constructor
      · rintro ⟨z, _, h, r⟩; linarith only [h, (ih z).1 r]
      · intro h; exact ⟨W j, non _, by linarith only [h], (ih _).2 le_rfl⟩
  have both i j B : pair i j B ↔ W i + W j≤B := by
    constructor
    · rintro ⟨U, V, rfl, x, y⟩; exact add_le_add ((rule ..).1 x) ((rule ..).1 y)
    · intro h; exact ⟨W i, B - W i, by ring, (rule ..).2 le_rfl, (rule ..).2 (by linarith)⟩
  have split i j (total : i + j=2 * n) : 2 * W n≤W i + W j ∧ (W i + W j=2 * W n → i=n ∧ j=n) := by
    have strict a b (lt : a<n) (sum : a + b=2 * n) : 2 * W n<W a + W b := by
      let k := n - a; have ak : a + k=n := by dsimp [k]; omega
      have bk : n + k=b := by dsimp [k]; omega
      have pk : (1 : ℝ)<2 ^ k := one_lt_pow₀ (by norm_num) (by dsimp [k]; omega)
      have pw : (2 : ℝ) ^ b=2 ^ a * (2 : ℝ) ^ k * 2 ^ k := by rw [← bk,← ak, pow_add, pow_add]
      have pn : (2 : ℝ) ^ n=2 ^ a * 2 ^ k := by rw [← ak, pow_add]
      dsimp [W]; rw [pw, pn]
      nlinarith only [mul_pos (pow_pos (by norm_num : (0 : ℝ)<2) a)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr pk.ne'))]
    rcases lt_trichotomy i n with l|eq|g
    · have h := strict i j l total; exact ⟨h.le, fun e => (h.ne e.symm).elim⟩
    · have e : j=n := by omega
      subst i; subst j; exact ⟨by linarith, fun _ => ⟨rfl, rfl⟩⟩
    · have h := strict j i (by omega) (by omega); rw [add_comm (W j)] at h
      exact ⟨h.le, fun e => (h.ne e.symm).elim⟩
  refine ⟨⟨⟨n, n, by omega, (both ..).2 (by linarith)⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro B ⟨i, j, sum, fit⟩; exact (split i j sum).1.trans ((both ..).1 fit)
  · intro i j sum; rw [both]; constructor
    · intro le; exact (split i j sum).2 (le_antisymm le (split i j sum).1)
    · rintro ⟨rfl, rfl⟩; linarith
  · intro B; rw [rule]
    have id : W (2 * n)=((2 : ℝ) ^ n + 1) / 2 * (2 * W n) := by
      dsimp [W]; rw [two_mul n, pow_add]; ring
    rw [id]
  · dsimp [W]; have q : (1 : ℝ)<2 ^ n := one_lt_pow₀ (by norm_num) live.ne'; linarith

end MathlibExt.GameTheory.SecondSettlementLine
