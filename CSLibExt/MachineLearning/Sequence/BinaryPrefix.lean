/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Sequence.HiddenMarkovLaw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A binary HMM with an all-zero branch

The initial state chooses between a deterministic zero stream and a marker `true` followed
by a run of the input HMM. The two new states are the zero state and the entry to the input.
-/

@[expose] public section

namespace Cslib.MachineLearning.Sequence.HiddenMarkov

open HiddenMarkovLaw

/-- **Fair binary prefix.** Given a real-weighted binary HMM, assign initial mass one half to
an absorbing zero-emitting state and one half to a one-emitting entry state. From the entry,
choose a source state with the given initial weights; thereafter copy the source transitions
and emissions. This defines weights without a normalization assumption.

Sources: Duitama et al., BMC Bioinformatics 12(Suppl 1):S53 (2011), Theorem 1, Fig. 2,
https://doi.org/10.1186/1471-2105-12-S1-S53. -/
noncomputable def fairPrefix {S : Type*} (h : HMM S Bool ℝ) : HMM (Option (Option S)) Bool ℝ where
  init
    | none | some none => 1 / 2
    | some (some _) => 0
  trans
    | none, none => 1
    | some none, some (some j) => h.init j
    | some (some i), some (some j) => h.trans i j
    | _, _ => 0
  emit
    | none, b => if b then 0 else 1
    | some none, b => if b then 1 else 0
    | some (some s), b => h.emit s b

/-- **Normalization of the fair prefix.** For any finite source state type and normalized
real binary HMM, the prefixed HMM has nonnegative weights, initial mass one, and stochastic
transition and emission rows.

Sources: Duitama et al., Theorem 1, Fig. 2, https://doi.org/10.1186/1471-2105-12-S1-S53;
normalization derived here. -/
theorem normalized_fairPrefix {S : Type*} [Fintype S] {h : HMM S Bool ℝ} (hn : Normalized h) :
    Normalized (fairPrefix h) := by
  constructor
  · rintro (_ | (_ | s)) <;> norm_num [fairPrefix]
  · norm_num [fairPrefix, Fintype.sum_option]
  · rintro (_ | (_ | s)) (_ | (_ | t)) <;> simp [fairPrefix, hn.init_nonneg, hn.trans_nonneg]
  · rintro (_ | (_ | s)) <;> simp [fairPrefix, Fintype.sum_option, hn.init_sum, hn.trans_sum]
  · rintro (_ | (_ | s)) (_ | _) <;> simp [fairPrefix, hn.emit_nonneg]
  · rintro (_ | (_ | s))
    · simp [fairPrefix]
    · simp [fairPrefix]
    · exact hn.emit_sum s

/-- **Prepending a bit.** A marker `b` followed by a binary stream `x` has value `b` at zero
and value `x i` at `i+1`.

Sources: Duitama et al., Theorem 1, https://doi.org/10.1186/1471-2105-12-S1-S53. -/
def marked (b : Bool) (x : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | i + 1 => x i

private lemma entry_zero {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (y : ℕ → Bool) (t : ℕ) :
    forward (fairPrefix h) y (t + 1) (some none) = 0 := by
  simp [forward, fairPrefix]

private lemma forward_source {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (b : Bool)
    (x : ℕ → Bool) (t : ℕ) (s : S) :
    forward (fairPrefix h) (marked b x) (t + 1) (some (some s)) =
      (if b then 1 / 2 else 0) * forward h x t s := by
  induction t generalizing s with
  | zero =>
    cases b <;> simp [marked, forward, fairPrefix, Fintype.sum_option]
    ring
  | succ t ih =>
    rw [forward, Fintype.sum_option, Fintype.sum_option, entry_zero]
    change (_ * (0 : ℝ) + (0 * _ + ∑ u, forward (fairPrefix h) (marked b x) (t + 1)
      (some (some u)) * h.trans u s)) * h.emit s (x (t + 1)) =
      _ * ((∑ u, forward h x t u * h.trans u s) * h.emit s (x (t + 1)))
    simp only [mul_zero, zero_mul, zero_add, ih, mul_assoc, ← Finset.mul_sum]

private lemma forward_zero {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (b : Bool)
    (x : ℕ → Bool) (t : ℕ) :
    forward (fairPrefix h) (marked b x) (t + 1) none =
      if b = false ∧ ∀ i ≤ t, x i = false then 1 / 2 else 0 := by
  induction t with
  | zero =>
    cases b <;> cases hx : x 0 <;> simp [forward, fairPrefix, marked, Fintype.sum_option, hx]
  | succ t ih =>
    rw [forward, Fintype.sum_option, Fintype.sum_option]
    change (forward (fairPrefix h) (marked b x) (t + 1) none * 1 +
      (_ * 0 + ∑ u : S, forward (fairPrefix h) (marked b x) (t + 1) (some (some u)) * 0)) *
      (if x (t + 1) then 0 else 1) = _
    have he : (∀ i ≤ t + 1, x i = false) ↔ (∀ i ≤ t, x i = false) ∧ x (t + 1) = false := by
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h _ le_rfl⟩
      · rintro ⟨h, hlast⟩ i hi
        exact (Nat.eq_or_lt_of_le hi).elim (fun e => e ▸ hlast) (fun hl => h i (by omega))
    cases hx : x (t + 1) <;> simp [ih, he, hx]

/-- **Likelihood of a binary marker and its suffix.** For any finite real-weighted binary HMM,
any binary stream `x`, marker `b` and natural `t`, the weight of `b,x₀,…,xₜ` in the prefixed
model is half the source likelihood for marker one. For marker zero it is one half if the
entire suffix is zero, and zero otherwise. No stochasticity hypothesis is required.

Sources: Duitama et al., Theorem 1, construction preceding (7),
https://doi.org/10.1186/1471-2105-12-S1-S53. -/
theorem likelihood_fairPrefix {S : Type*} [Fintype S] (h : HMM S Bool ℝ) (b : Bool)
    (x : ℕ → Bool) (t : ℕ) :
    likelihood (fairPrefix h) (marked b x) (t + 1) =
      if b then likelihood h x t / 2 else if ∀ i ≤ t, x i = false then 1 / 2 else 0 := by
  rw [likelihood_eq_sum_forward, Fintype.sum_option, Fintype.sum_option, entry_zero,
    forward_zero, likelihood_eq_sum_forward]
  simp_rw [forward_source]
  cases b <;> simp [← Finset.mul_sum]
  ring

end Cslib.MachineLearning.Sequence.HiddenMarkov
