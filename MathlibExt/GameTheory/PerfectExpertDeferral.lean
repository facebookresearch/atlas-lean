/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # A single deferral in deterministic binary expert prediction -/

@[expose] public section
namespace MathlibExt.GameTheory.PerfectExpertDeferral

/-- **Forced mistakes in a split of surviving experts.** In a binary prediction game at
least one of $n$ surviving experts is always correct. A genuine disagreement splits them
into two nonempty groups. The learner sees both sizes and predicts a label, or defers
if its single deferral remains. The adversary chooses a surviving group after that
choice, charging one mistake for a wrong prediction and none for deferral. The Boolean
flag records whether deferral remains. The predicate asks whether at least $k$ mistakes
can be forced within $h$ further disagreements. Unanimous advice need not be queried.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 18.1.3, p. 313, treats a perfect
expert among binary advisers. The single-deferral game is defined here. -/
def Forces : ℕ → Bool → ℕ → ℕ → Prop
  | 0, _, k, n => k=0 ∧ 0 < n
  | h + 1, p, k, n => (k=0 ∧ 0 < n) ∨ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b=n ∧
      (Forces h p k a ∨ Forces h p (k - 1) b) ∧
      (Forces h p (k - 1) a ∨ Forces h p k b) ∧
      (p=true → Forces h false k a ∨ Forces h false k b)

private def cap (p : Bool) (k : ℕ) := if p then 2 * (2 ^ k) - 1 else 2 ^ k

private theorem lower (h : ℕ) (p : Bool) (k n : ℕ) (win : Forces h p k n) :
    cap p k ≤ n ∧ (0 < k → k + (if p then 1 else 0) ≤ h) := by
  induction h generalizing p k n with
  | zero => obtain ⟨rfl, pos⟩ := win; cases p <;> simp [cap] <;> omega
  | succ h ih =>
    rcases win with ⟨rfl, pos⟩|⟨a, b, ap, bp, rfl, u, v, w⟩
    · cases p <;> simp [cap] <;> omega
    · cases k with
      | zero => cases p <;> simp [cap] <;> omega
      | succ k =>
        have l := u.imp (ih _ _ _) (ih _ _ _)
        have r := v.imp (ih _ _ _) (ih _ _ _)
        have pos : 0 < 2 ^ k := Nat.two_pow_pos k
        cases p
        · simp only [cap, Bool.false_eq_true, ite_false, Nat.pow_succ, Nat.succ_sub_one] at *; omega
        · have abst := (w rfl).imp (ih _ _ _) (ih _ _ _)
          simp only [cap, ite_true, Bool.false_eq_true, ite_false, Nat.pow_succ,
            Nat.succ_sub_one] at *
          omega

private theorem build (h : ℕ) (p : Bool) (k n : ℕ) (lo : cap p k ≤ n)
    (time : k + (if p then 1 else 0) ≤ h) : Forces h p k n := by
  induction h generalizing p k n with
  | zero => have z : k=0 := by omega
            subst k; exact ⟨rfl, by cases p <;> simp [cap] at lo <;> omega⟩
  | succ h ih =>
    cases k with
    | zero => exact Or.inl ⟨rfl, by cases p <;> simp [cap] at lo <;> omega⟩
    | succ k =>
      let a := cap p k; let b := n - a
      have pos := Nat.two_pow_pos k
      have size : 0 < a ∧ a ≤ b ∧ a + b=n ∧ (p=true → cap false (k + 1) ≤ b) := by
        cases p with
        | false =>
          change 2 ^ (k + 1) ≤ n at lo; rw [Nat.pow_succ] at lo
          change 0 < 2 ^ k ∧ 2 ^ k ≤ n - 2 ^ k ∧ 2 ^ k + (n - 2 ^ k)=n ∧ _
          exact ⟨pos, by omega, by omega, fun e => by cases e⟩
        | true =>
          change 2 * (2 ^ (k + 1)) - 1 ≤ n at lo; rw [Nat.pow_succ] at lo
          change 0 < 2 * (2 ^ k) - 1 ∧ 2 * (2 ^ k) - 1 ≤ n - (2 * (2 ^ k) - 1) ∧
            2 * (2 ^ k) - 1 + (n - (2 * (2 ^ k) - 1))=n ∧
            (true=true → 2 ^ (k + 1) ≤ n - (2 * (2 ^ k) - 1))
          rw [Nat.pow_succ]; omega
      obtain ⟨ap, ab, total, enough⟩ := size
      have lt : k + (if p then 1 else 0) ≤ h := by omega
      apply Or.inr; refine ⟨a, b, ap, ap.trans_le ab, total, Or.inr ?_, Or.inl ?_, ?_⟩
      · exact ih p k b ab lt
      · exact ih p k a le_rfl lt
      · intro eq; subst p; exact Or.inr (ih false (k + 1) b (enough rfl) (by simp at time ⊢; omega))

/-- **Joint pool-size and round threshold with one free deferral.** Fix $m≥0$. Against a
deterministic learner who may defer once, the adversary can force more than $m$ mistakes
in at most $h$ disagreements exactly when there are at least $2^{m+2}-1$ surviving experts
and $h≥m+2$. The expert pool may be larger than the minimum. A deferred round reveals
its correct label and discards inconsistent experts just like a predicted round; it is
not a fixed-cost third prediction that may be used repeatedly.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 18.1.3, p. 313, gives an expected
mistake lower bound without a deferral. The deterministic single-use thresholds are proved here. -/
theorem threshold (h m n : ℕ) : Forces h true (m + 1) n ↔ 2 ^ (m + 2) - 1 ≤ n ∧ m + 2 ≤ h := by
  have eq : cap true (m + 1)=2 ^ (m + 2) - 1 := by dsimp [cap]; rw [pow_succ 2 (m + 1)]; omega
  constructor
  · intro win; obtain ⟨size, tm⟩ := lower h true (m + 1) n win
    exact ⟨eq ▸ size, tm (by omega)⟩
  · rintro ⟨size, tm⟩; exact build h true (m + 1) n (eq ▸ size) tm

end MathlibExt.GameTheory.PerfectExpertDeferral
