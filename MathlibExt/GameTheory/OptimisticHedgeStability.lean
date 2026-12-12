/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.OptimisticHedgeFixedPoint
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Stability of Optimistic Hedge iterates

Optimistic Hedge with step size `η` reweights a mixed strategy `x` by the factors
`exp (-η (2 ℓ(a) - ℓ'(a)))` and normalizes (`expWeight`). For losses in `[0, 1]` every exponent
lies in `[-2η, η]`, and so does the logarithm of the normalizer, an `x`-average of the factors.
So consecutive iterates have coordinatewise ratios in `[exp (-3η), exp (3η)]`, hence within
`exp (6η)` in both directions (`optimisticHedge_ratio_le`).

## Main results

* `optimisticHedge_ratio_le`: the ratio bounds along every run of the update.

## References

* C. Daskalakis, M. Fishelson and N. Golowich, *Near-Optimal No-Regret Learning in General Games*,
  NeurIPS 2021, arXiv:2108.06924, update (1) and the proof of Lemma 4.2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.OptimisticHedgeStability

open Finset Real
open MathlibExt.GameTheory.OptimisticHedge (expWeight)

variable {n : ℕ}

-- One step of the update: the iterate stays a positive mixed strategy, and every ratio lies in
-- `[exp (-3η), exp (3η)]`.
private theorem step {η : ℝ} (hη : 0 ≤ η) {x ℓ ℓ' : Fin n → ℝ} (hx : ∀ a, 0 < x a)
    (hs : ∑ a, x a = 1) (hℓ : ∀ a, 0 ≤ ℓ a ∧ ℓ a ≤ 1) (hℓ' : ∀ a, 0 ≤ ℓ' a ∧ ℓ' a ≤ 1) :
    let y := expWeight x fun a => -η * (2 * ℓ a - ℓ' a)
    (∀ a, 0 < y a) ∧ ∑ a, y a = 1 ∧
      ∀ a, exp (-(3 * η)) ≤ y a / x a ∧ y a / x a ≤ exp (3 * η) := by
  intro y
  set g : Fin n → ℝ := fun a => -η * (2 * ℓ a - ℓ' a)
  have hg : ∀ a, -(2 * η) ≤ g a ∧ g a ≤ η := fun a => by
    have := hℓ a
    have := hℓ' a
    constructor <;> simp only [g] <;> nlinarith
  set Z := ∑ l, x l * exp (g l)
  have hZlo : exp (-(2 * η)) ≤ Z := by
    calc exp (-(2 * η)) = ∑ l, x l * exp (-(2 * η)) := by rw [← sum_mul, hs, one_mul]
      _ ≤ Z := sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (exp_le_exp.2 (hg l).1) (hx l).le
  have hZhi : Z ≤ exp η := by
    calc Z ≤ ∑ l, x l * exp η :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (exp_le_exp.2 (hg l).2) (hx l).le
      _ = exp η := by rw [← sum_mul, hs, one_mul]
  have hZ : 0 < Z := lt_of_lt_of_le (exp_pos _) hZlo
  have hy : ∀ a, y a = x a * exp (g a) / Z := fun a => rfl
  have hratio : ∀ a, y a / x a = exp (g a) / Z := fun a => by
    rw [hy]
    field_simp [(hx a).ne']
  refine ⟨fun a => by rw [hy]; exact div_pos (mul_pos (hx a) (exp_pos _)) hZ, ?_, fun a => ?_⟩
  · simp only [hy, ← Finset.sum_div]
    exact div_self hZ.ne'
  · rw [hratio]
    constructor
    · rw [le_div_iff₀ hZ]
      calc exp (-(3 * η)) * Z ≤ exp (-(3 * η)) * exp η :=
            mul_le_mul_of_nonneg_left hZhi (exp_pos _).le
        _ = exp (-(2 * η)) := by rw [← exp_add]; ring_nf
        _ ≤ exp (g a) := exp_le_exp.2 (hg a).1
    · rw [div_le_iff₀ hZ]
      calc exp (g a) ≤ exp η := exp_le_exp.2 (hg a).2
        _ = exp (3 * η) * exp (-(2 * η)) := by rw [← exp_add]; ring_nf
        _ ≤ exp (3 * η) * Z := mul_le_mul_of_nonneg_left hZlo (exp_pos _).le

/-- **Stability of Optimistic Hedge iterates.** Let $\eta \ge 0$, let $\ell_t \in [0, 1]^n$ be
the loss vector of round $t \ge 1$ and $\ell_0 \in [0, 1]^n$ the initial prediction, and let
$x_t$ be the mixed strategy of round $t \ge 1$, where $x_1$ has positive coordinates summing to
$1$ and Optimistic Hedge updates
$x_{t+1}(a) \propto x_t(a) \exp(-\eta (2 \ell_t(a) - \ell_{t-1}(a)))$ for $t \ge 1$ (`expWeight`).
Then for every $t \ge 1$ and every action $a$, $x_t(a) > 0$, and the ratios of consecutive
iterates satisfy $x_{t+1}(a) / x_t(a) \le \exp(6\eta)$ and $x_t(a) / x_{t+1}(a) \le \exp(6\eta)$;
more precisely, $\exp(-3\eta) \le x_{t+1}(a) / x_t(a) \le \exp(3\eta)$.

Source's version: Daskalakis, Fishelson and Golowich state the bound $\exp(6\eta)$ for Optimistic
Hedge in a game, started from the uniform strategy with $\ell_0 = 0$.

Source: C. Daskalakis, M. Fishelson and N. Golowich, *Near-Optimal No-Regret Learning in General
Games*, NeurIPS 2021, numbering of arXiv:2108.06924v2 (the version read), §2, update (1), and
Appendix C.3, proof of Lemma 4.2; the bound $\exp(3\eta)$, and the extension to any loss sequence
in $[0, 1]^n$, any positive first strategy, any initial prediction in $[0, 1]^n$ and $\eta = 0$,
are derived here. -/
theorem optimisticHedge_ratio_le {η : ℝ} (hη : 0 ≤ η) {x ℓ : ℕ → Fin n → ℝ}
    (hx1 : ∀ a, 0 < x 1 a) (hs1 : ∑ a, x 1 a = 1) (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    (hupd : ∀ t, 1 ≤ t → x (t + 1) = expWeight (x t) fun a => -η * (2 * ℓ t a - ℓ (t - 1) a))
    {t : ℕ} (ht : 1 ≤ t) (a : Fin n) :
    0 < x t a ∧ x (t + 1) a / x t a ≤ exp (6 * η) ∧ x t a / x (t + 1) a ≤ exp (6 * η) ∧
      exp (-(3 * η)) ≤ x (t + 1) a / x t a ∧ x (t + 1) a / x t a ≤ exp (3 * η) := by
  -- the iterates stay positive mixed strategies
  have hpos : ∀ t, 1 ≤ t → (∀ a, 0 < x t a) ∧ ∑ a, x t a = 1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨hx1, hs1⟩
    | succ t ht ih =>
      have h := step hη ih.1 ih.2 (hℓ t) (hℓ (t - 1))
      rw [hupd t ht]
      exact ⟨h.1, h.2.1⟩
  obtain ⟨hxt, hst⟩ := hpos t ht
  have h := (step hη hxt hst (hℓ t) (hℓ (t - 1))).2.2 a
  rw [← hupd t ht] at h
  have hy := (hpos (t + 1) (by omega)).1 a
  have h36 : exp (3 * η) ≤ exp (6 * η) := exp_le_exp.2 (by linarith)
  refine ⟨hxt a, h.2.trans h36, ?_, h.1, h.2⟩
  have hinv : x t a / x (t + 1) a = (x (t + 1) a / x t a)⁻¹ := (inv_div _ _).symm
  rw [hinv]
  calc (x (t + 1) a / x t a)⁻¹ ≤ (exp (-(3 * η)))⁻¹ :=
        inv_anti₀ (exp_pos _) h.1
    _ = exp (3 * η) := by rw [← exp_neg, neg_neg]
    _ ≤ exp (6 * η) := h36

end MathlibExt.GameTheory.OptimisticHedgeStability
