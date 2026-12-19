/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# Sharp endpoint bounds for a change between incomplete binary cohorts

In two finite cohorts with unresolved binary outcomes, the change in all-episode risk between the
periods ranges exactly from `L₁ - U₀` to `U₁ - L₀`, where `L_t` and `U_t` are the risks obtained
by marking every unresolved episode negative or positive (`isLeast_isGreatest_riskChange`).

Source: Horowitz and Manski, "Nonparametric Analysis of Randomized Experiments With Missing
Covariate and Outcome Data", https://doi.org/10.1080/01621459.2000.10473902, Section 2.1,
Theorem 1 and Corollary 1.1.
-/

@[expose] public section

namespace MathlibExt.Biology.Epidemiology.IncompleteCohorts

open Finset

/-- **Sharp endpoint bounds for a change between incomplete binary cohorts.** In each of two
disjoint finite cohorts `t = 0, 1`, fix eligible, recorded and event counts `(N_t, r_t, e_t)`
with `N_t > 0`, the known statuses being correct (the setting has `e_t ≤ r_t ≤ N_t`, which the
statement does not need; `N_t - r_t` is natural-number subtraction). A completion assigns a
binary outcome to each of the `m_t = N_t - r_t` unresolved episodes of each cohort, independently
in the two cohorts (functions `f_t : Fin m_t → Bool`), and gives the all-episode risk
`(e_t + #{i | f_t i = true}) / N_t`. With `L_t = e_t / N_t` and `U_t = (e_t + m_t) / N_t`, the
risk change (period `1` minus period `0`) over all completions has least value `L₁ - U₀` and
greatest value `U₁ - L₀`.

Source: Horowitz and Manski, "Nonparametric Analysis of Randomized Experiments With Missing
Covariate and Outcome Data", https://doi.org/10.1080/01621459.2000.10473902, Section 2.1,
Theorem 1 and Corollary 1.1 (the population version; this is its finite binary counterpart). -/
public theorem isLeast_isGreatest_riskChange (N₀ r₀ e₀ N₁ r₁ e₁ : ℕ) (hN₀ : 0 < N₀)
    (hN₁ : 0 < N₁) :
    IsLeast {d : ℝ | ∃ (f₀ : Fin (N₀ - r₀) → Bool) (f₁ : Fin (N₁ - r₁) → Bool),
        d = ((e₁ + #{i | f₁ i = true} : ℕ) : ℝ) / N₁ - ((e₀ + #{i | f₀ i = true} : ℕ) : ℝ) / N₀}
      ((e₁ : ℝ) / N₁ - ((e₀ + (N₀ - r₀) : ℕ) : ℝ) / N₀) ∧
    IsGreatest {d : ℝ | ∃ (f₀ : Fin (N₀ - r₀) → Bool) (f₁ : Fin (N₁ - r₁) → Bool),
        d = ((e₁ + #{i | f₁ i = true} : ℕ) : ℝ) / N₁ - ((e₀ + #{i | f₀ i = true} : ℕ) : ℝ) / N₀}
      (((e₁ + (N₁ - r₁) : ℕ) : ℝ) / N₁ - (e₀ : ℝ) / N₀) := by
  have hN₀' : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  have hN₁' : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
  -- The number of positives among `m` unresolved episodes lies between `0` and `m`.
  have hcard : ∀ {m : ℕ} (f : Fin m → Bool), #{i | f i = true} ≤ m := fun {m} f => by
    simpa using Finset.card_filter_le (univ : Finset (Fin m)) (fun i => f i = true)
  have hall : ∀ m : ℕ, #{i : Fin m | (fun _ => true) i = true} = m := fun m => by simp
  have hnone : ∀ m : ℕ, #{i : Fin m | (fun _ => false) i = true} = 0 := fun m => by simp
  -- Risks are monotone in the number of positives.
  have hmono : ∀ (e a b N : ℕ), a ≤ b → 0 < (N : ℝ) →
      ((e + a : ℕ) : ℝ) / N ≤ ((e + b : ℕ) : ℝ) / N := fun e a b N hab hN => by
    apply div_le_div_of_nonneg_right _ hN.le
    exact_mod_cast Nat.add_le_add_left hab e
  refine ⟨⟨⟨fun _ => true, fun _ => false, ?_⟩, ?_⟩, ⟨⟨fun _ => false, fun _ => true, ?_⟩, ?_⟩⟩
  · rw [hall, hnone]
    simp
  · rintro d ⟨f₀, f₁, rfl⟩
    have h1 := hmono e₁ 0 #{i | f₁ i = true} N₁ (Nat.zero_le _) hN₁'
    have h0 := hmono e₀ #{i | f₀ i = true} (N₀ - r₀) N₀ (hcard f₀) hN₀'
    simp only [add_zero] at h1
    linarith
  · rw [hall, hnone]
    simp
  · rintro d ⟨f₀, f₁, rfl⟩
    have h1 := hmono e₁ #{i | f₁ i = true} (N₁ - r₁) N₁ (hcard f₁) hN₁'
    have h0 := hmono e₀ 0 #{i | f₀ i = true} N₀ (Nat.zero_le _) hN₀'
    simp only [add_zero] at h0
    linarith

end MathlibExt.Biology.Epidemiology.IncompleteCohorts
