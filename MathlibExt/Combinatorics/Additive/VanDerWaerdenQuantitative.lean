/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.VanDerWaerdenForcingNumber

/-!
# Forcing and avoiding finite monochromatic progressions

For the zero-based interval convention of `vanDerWaerdenNumber`, a coloring that avoids a
progression of length `k` in `[0, N)` gives the strict lower bound `N < vanDerWaerdenNumber r k`
whenever some positive size forces such a progression. This explicitly distinguishes avoidance
from the empty-infimum case in the forcing number's definition.
-/

public section

namespace MetaMathlibExt.VanDerWaerdenQuantitative

/-- A coloring has a monochromatic progression of length `k` in `[0, N)` with positive step. -/
def HasProgression {α : Type*} (c : ℕ → α) (k N : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ j < k, c (a + j * d) = c a

/-- Unpack a progression into its start, positive step, endpoint bound and color equalities. -/
theorem hasProgression_iff {α : Type*} (c : ℕ → α) (k N : ℕ) :
    HasProgression c k N ↔
      ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ j < k, c (a + j * d) = c a := by
  rw [HasProgression]

/-- A progression in a smaller initial interval also lies in a larger one. -/
theorem HasProgression.mono {α : Type*} {c : ℕ → α} {k N M : ℕ}
    (h : HasProgression c k N) (hNM : N ≤ M) : HasProgression c k M := by
  obtain ⟨a, d, hd, hend, hc⟩ := (hasProgression_iff c k N).mp h
  exact (hasProgression_iff c k M).mpr ⟨a, d, hd, hend.trans_le hNM, hc⟩

/-- A positive interval size is forcing if every coloring by `r` colors has a progression. -/
def ForcesProgression (r k N : ℕ) : Prop :=
  0 < N ∧ ∀ c : ℕ → Fin r, HasProgression c k N

/-- Forcing requires positivity and a progression for every coloring. -/
theorem forcesProgression_iff (r k N : ℕ) :
    ForcesProgression r k N ↔ 0 < N ∧ ∀ c : ℕ → Fin r, HasProgression c k N := by
  rw [ForcesProgression]

private theorem forcing_set_eq (r k : ℕ) :
    {N : ℕ | ForcesProgression r k N} =
      {N : ℕ | 0 < N ∧ ∀ c : ℕ → Fin r, ∃ a d : ℕ,
        0 < d ∧ a + (k - 1) * d < N ∧ ∀ j < k, c (a + j * d) = c a} := by
  ext N
  simp only [Set.mem_ofPred_eq, forcesProgression_iff, hasProgression_iff]

/-- **Least forcing size.** For `r` colors and progression length `k`, if some positive `N` forces a
monochromatic `k`-term progression with positive step in `[0, N)` for every coloring `c : ℕ → Fin r`
(`ForcesProgression r k N`), then `vanDerWaerdenNumber r k` is the least such `N`. -/
theorem isLeast_forcingSizes {r k : ℕ} (hn : ∃ N, ForcesProgression r k N) :
    IsLeast {N : ℕ | ForcesProgression r k N} (vanDerWaerdenNumber r k) := by
  rw [forcing_set_eq]
  rcases (vanDerWaerdenNumber_eq_iff r k (vanDerWaerdenNumber r k)).mp rfl with h | ⟨he, _⟩
  · exact h
  · obtain ⟨N, hN⟩ := hn
    have hm : N ∈ {M : ℕ | ForcesProgression r k M} := hN
    rw [forcing_set_eq, he] at hm
    exact (Set.notMem_empty N hm).elim

/-- **Forcing sizes bound the van der Waerden number.** For `r` colors and progression length `k`,
if a positive `N` forces a monochromatic `k`-term progression with positive step in `[0, N)` for
every coloring `c : ℕ → Fin r` (`ForcesProgression r k N`), then `vanDerWaerdenNumber r k ≤ N`. -/
theorem number_le_of_forces {r k N : ℕ} (hN : ForcesProgression r k N) :
    vanDerWaerdenNumber r k ≤ N :=
  (isLeast_forcingSizes ⟨N, hN⟩).2 hN

/-- In the nonempty forcing regime, an avoiding coloring gives a strict lower bound. -/
theorem lt_number_of_avoids {r k N : ℕ} (hn : ∃ M, ForcesProgression r k M)
    {c : ℕ → Fin r} (hc : ¬ HasProgression c k N) : N < vanDerWaerdenNumber r k := by
  have hw := (isLeast_forcingSizes hn).1
  have hW := (forcesProgression_iff r k (vanDerWaerdenNumber r k)).mp hw
  exact lt_of_not_ge fun hle => hc ((hW.2 c).mono hle)

/-- A positive size below the forcing number admits an avoiding coloring. -/
theorem exists_avoiding_of_lt_number {r k N : ℕ} (hN : 0 < N)
    (h : N < vanDerWaerdenNumber r k) : ∃ c : ℕ → Fin r, ¬ HasProgression c k N := by
  classical
  by_contra! hc
  exact (not_le_of_gt h) (number_le_of_forces ((forcesProgression_iff r k N).mpr ⟨hN, hc⟩))

end MetaMathlibExt.VanDerWaerdenQuantitative
