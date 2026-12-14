/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Set.Card

/-!
# Breakdown of the classical balanced state

Population-averaged rates `r ∈ ℝⁿ` of a recurrent network obey
`τ ṙ = -r + f(JKbar [W r + X])`, where `W` is the effective connectivity,
`X` the external input and `JKbar` the coupling strength. In the classical
balanced state the total input `I = JKbar [W r + X]` stays `O(1)` while
`JKbar → ∞`, so in the limit `r = -W⁻¹ X`, a linear function of the stimulus
that balanced network theory requires to be nonnegative.

Baker, Zhu and Rosenbaum show this breaks down: for a nonsingular Dale's-law
matrix with a positive entry, there are infinitely many purely excitatory
stimuli `X` (all entries positive) for which `-W⁻¹ X` has a negative entry.

The proof follows the source. Let `σ_b = 1` on excitatory columns and `σ_b = -1` on the others,
so that every product `W a b σ_b` is nonnegative. Every row of `W` has a nonzero entry, so
`Y = W σ` is entrywise positive, and for each `t > 0` the stimulus `X = t Y` gives
`-W⁻¹ X = -t σ`, which is negative on an excitatory column. The hypothesis that every column of
`W` is nonzero follows from nonsingularity; the proof does not use it, and its binder is `_hcol`.

Sources: C. Baker, V. Zhu, R. Rosenbaum, "Nonlinear stimulus representations
in neural circuits with approximate excitatory-inhibitory balance", PLoS
Computational Biology 16 (2020) e1008192, Results (rate model, Eq. 1; total
input, Eq. 2; balanced rates, Eq. 3) and Methods (Theorem 1 with proof),
https://doi.org/10.1371/journal.pcbi.1008192 (PMC7526938).
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.BalancedStateBreakdownWanted

open Matrix

/-- **Dale's law**: each column of a real square matrix `W` is entrywise nonnegative
(excitatory) or entrywise nonpositive (inhibitory). -/
def DalesLaw {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ b, (∀ a, 0 ≤ W a b) ∨ (∀ a, W a b ≤ 0)

/-- The sign pattern of the columns: `1` on excitatory columns, `-1` on the others. -/
private noncomputable def columnSign {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b : Fin n) :
    ℝ := by
  classical
  exact if ∀ a, 0 ≤ W a b then 1 else -1

/-- **Breakdown of the classical balanced state** (Baker, Zhu and Rosenbaum 2020,
Methods, Theorem 1 and the remark after its proof). Let `W` be a real nonsingular
`n × n` matrix satisfying Dale's law, with every column nonzero and at least one
positive entry. Then the
set of purely excitatory stimuli `X` (all entries strictly positive) for which
the balanced rate vector `r = -W⁻¹ X` has a negative entry is infinite (hence
nonempty).

The positive-entry hypothesis forces `n ≥ 1` and guarantees an excitatory
column; nonsingularity gives every row a nonzero entry, which is what makes
each constructed `X` strictly positive.

Sources: C. Baker, V. Zhu, R. Rosenbaum, "Nonlinear stimulus representations
in neural circuits with approximate excitatory-inhibitory balance", PLoS
Computational Biology 16 (2020) e1008192, Methods (Theorem 1 and the remark after its
proof), https://doi.org/10.1371/journal.pcbi.1008192. -/
public theorem infinite_pos_stimulus_neg_rate
    (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (hdet : W.det ≠ 0)
    (hdale : DalesLaw W)
    (_hcol : ∀ b, ∃ a, W a b ≠ 0)
    (hpos : ∃ a b, 0 < W a b) :
    Set.Infinite {X : Fin n → ℝ | (∀ a, 0 < X a) ∧ ∃ a, (-(W⁻¹ *ᵥ X)) a < 0} := by
  classical
  obtain ⟨a₀, b₀, hab₀⟩ := hpos
  set σ : Fin n → ℝ := columnSign W with hσ
  -- every term `W a b σ_b` is nonnegative, and positive when `W a b ≠ 0`
  have hterm : ∀ a b, 0 ≤ W a b * σ b := by
    intro a b
    simp only [hσ, columnSign]
    split_ifs with h
    · simpa using h a
    · rcases hdale b with h' | h'
      · exact absurd h' h
      · nlinarith [h' a]
  have hterm_pos : ∀ a b, W a b ≠ 0 → 0 < W a b * σ b := by
    intro a b hW
    simp only [hσ, columnSign]
    split_ifs with h
    · simpa using lt_of_le_of_ne (h a) (Ne.symm hW)
    · rcases hdale b with h' | h'
      · exact absurd h' h
      · have := lt_of_le_of_ne (h' a) hW
        linarith
  have hexc : ∀ a, 0 ≤ W a b₀ := by
    rcases hdale b₀ with h' | h'
    · exact h'
    · exact absurd (h' a₀) (not_le.mpr hab₀)
  have hσb₀ : σ b₀ = 1 := by
    simp [hσ, columnSign, hexc]
  -- every row of `W` has a nonzero entry
  have hrow : ∀ a, ∃ b, W a b ≠ 0 := by
    intro a
    by_contra h
    simp only [not_exists, not_not] at h
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero a h)
  -- `Y = W σ` is entrywise positive
  have hY : ∀ a, 0 < (W *ᵥ σ) a := by
    intro a
    obtain ⟨b, hb⟩ := hrow a
    simp only [mulVec, dotProduct]
    exact Finset.sum_pos' (fun c _ => hterm a c) ⟨b, Finset.mem_univ _, hterm_pos a b hb⟩
  have hinv : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W (isUnit_iff_ne_zero.mpr hdet)
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m : ℝ) + 1) • (W *ᵥ σ))
    ?_ ?_
  · intro m m' h
    have := congrFun h a₀
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have h0 := (hY a₀).ne'
    have : (m : ℝ) + 1 = m' + 1 := mul_right_cancel₀ h0 this
    exact_mod_cast add_right_cancel this
  · intro m
    refine ⟨fun a => ?_, b₀, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_pos (by positivity) (hY a)
    · rw [mulVec_smul, mulVec_mulVec, hinv, one_mulVec]
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hσb₀]
      linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]

end WantedExt.Biology.Neuroscience.BalancedStateBreakdownWanted
