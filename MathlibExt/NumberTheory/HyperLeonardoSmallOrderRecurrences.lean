/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.NumberTheory.HyperLeonardo

/-! # Recurrences for hyper-Leonardo numbers of small order -/

namespace MetaMathlibExt

-- One partial summation turns the recurrence's correction into its running sum,
-- with the new constant fixed by the initial values.
private theorem hyperLeonardo_recurrence_step (r : ℕ) (a b : ℕ → ℤ)
    (ha : ∀ n, hyperLeonardo r (n + 2) = hyperLeonardo r (n + 1) + hyperLeonardo r n + a n)
    (hinit : hyperLeonardo r 2 = hyperLeonardo (r + 1) 0 + b 0)
    (hb : ∀ n, b (n + 1) = b n + a (n + 1)) :
    ∀ n, hyperLeonardo (r + 1) (n + 2) =
      hyperLeonardo (r + 1) (n + 1) + hyperLeonardo (r + 1) n + b n := by
  have hsplit : ∀ n, hyperLeonardo r (n + 2) = hyperLeonardo (r + 1) n + b n := by
    intro n
    induction n with
    | zero => exact hinit
    | succ n ih =>
      rw [ha (n + 1), hyperLeonardo_succ_succ r n, hb n, ih]
      omega
  intro n
  rw [hyperLeonardo_succ_succ r (n + 1), hsplit n]
  exact (add_assoc _ _ _).symm

/-- **Recurrences for the hyper-Leonardo numbers of orders zero, one and two.** The
hyper-Leonardo numbers $Le^{(r)}_n$ satisfy $Le^{(0)}_0 = Le^{(0)}_1 = 1$, $Le^{(1)}_0 = 1$,
$Le^{(1)}_1 = 2$, $Le^{(2)}_0 = 1$ and $Le^{(2)}_1 = 3$, and for every natural number $n \ge 2$,
$$Le^{(0)}_n = Le^{(0)}_{n-1} + Le^{(0)}_{n-2} + 1,$$
$$Le^{(1)}_n = Le^{(1)}_{n-1} + Le^{(1)}_{n-2} + \binom{n-1}{1} + 1,$$
$$Le^{(2)}_n = Le^{(2)}_{n-1} + Le^{(2)}_{n-2} + \binom{n}{2} + \binom{n-1}{1} + 2.$$

Source: Elen Viviani Pereira Spreafico and Paula Maria Machado Cruz Catarino, *A Note on
Hyper-Leonardo Numbers*, INTEGERS 26 (2026), Article A48, Proposition 1
(`integers-2026-A48-prop-1`). -/
public theorem hyperLeonardo_recurrence_small_order :
    (∀ n, hyperLeonardo 0 (n + 2) = hyperLeonardo 0 (n + 1) + hyperLeonardo 0 n + 1) ∧
    hyperLeonardo 0 0 = 1 ∧ hyperLeonardo 0 1 = 1 ∧
    (∀ n, hyperLeonardo 1 (n + 2) =
      hyperLeonardo 1 (n + 1) + hyperLeonardo 1 n + ((n + 1).choose 1 : ℕ) + 1) ∧
    hyperLeonardo 1 0 = 1 ∧ hyperLeonardo 1 1 = 2 ∧
    (∀ n, hyperLeonardo 2 (n + 2) = hyperLeonardo 2 (n + 1) + hyperLeonardo 2 n +
      ((n + 2).choose 2 : ℕ) + ((n + 1).choose 1 : ℕ) + 2) ∧
    hyperLeonardo 2 0 = 1 ∧ hyperLeonardo 2 1 = 3 := by
  let a : ℕ → ℤ := fun n => ↑((n + 1).choose 1) + 1
  let b : ℕ → ℤ := fun n => ↑((n + 2).choose 2) + ↑((n + 1).choose 1) + 2
  have hzero : ∀ n, hyperLeonardo 0 (n + 2) = hyperLeonardo 0 (n + 1) + hyperLeonardo 0 n + 1 :=
    fun _ => rfl
  have h₁ := hyperLeonardo_recurrence_step 0 (fun _ => 1) a hzero (by decide) (by
    intro n
    dsimp [a]
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one])
  have h₂ := hyperLeonardo_recurrence_step 1 a b h₁ (by decide) (by
    intro n
    have hpascal : (n + 1 + 2).choose 2 = (n + 2).choose 1 + (n + 2).choose 2 :=
      Nat.choose_succ_succ' (n + 2) 1
    dsimp [a, b]
    rw [hpascal]
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    omega)
  refine ⟨hzero, by decide, by decide, ?_, by decide, by decide, ?_, by decide, by decide⟩
  · intro n
    have hn := h₁ n
    dsimp [a] at hn
    omega
  · intro n
    have hn := h₂ n
    dsimp [b] at hn
    omega

end MetaMathlibExt
