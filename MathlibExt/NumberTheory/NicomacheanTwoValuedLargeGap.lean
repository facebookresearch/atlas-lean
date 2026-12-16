/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.NumberTheory.NicomacheanTranslations
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-valued Nicomachean sequences with a large normalized gap

The gap between the two values, divided by the length of the sequence, is unbounded.
-/

namespace MetaMathlibExt

/-- **Two-valued Nicomachean sequences have unbounded normalized gaps.** For every $T \in \mathbb R$
there are positive integers $a < b$ and a finite sequence $\sigma$ of length $L$ whose only values
are $a$ and $b$, both occurring, such that the square of its sum equals the sum of its cubes and
$(b-a)/L > T$.

Source: Derived here by an explicit construction, strengthening the bound in
`exists_two_valued_nicomachean_large_gap`. -/
public theorem exists_two_valued_nicomachean_gap_gt (T : ℝ) :
    ∃ a b : ℤ, 0 < a ∧ a < b ∧ ∃ σ : List ℤ, (∀ x ∈ σ, x = a ∨ x = b) ∧ a ∈ σ ∧ b ∈ σ ∧
      nicomacheanNu σ = 0 ∧ T < ((b - a : ℤ) : ℝ) / σ.length := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * T)
  -- For m = n + 2, take 2p copies of a and two copies of b, where p = m³ − 2m.
  let p : ℕ := n ^ 3 + 6 * n ^ 2 + 10 * n + 4
  let a : ℤ := (p : ℤ) + ((n : ℤ) + 2)
  let b : ℤ := ((n : ℤ) + 2) * a
  let σ := List.replicate (2 * p) a ++ List.replicate 2 b
  have hp : 0 < p := by dsimp only [p]; omega
  have ha : 0 < a := by dsimp only [a]; positivity
  have hm : (1 : ℤ) < (n : ℤ) + 2 := by omega
  have hab : a < b := by simpa [b] using mul_lt_mul_of_pos_right hm ha
  refine ⟨a, b, ha, hab, σ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (List.eq_of_mem_replicate hx)
    · exact Or.inr (List.eq_of_mem_replicate hx)
  · exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
  · exact List.mem_append_right _ (List.mem_replicate.mpr ⟨by decide, rfl⟩)
  · -- The sum is 2a² and the sum of cubes is 4a⁴.
    simp only [σ, nicomacheanNu, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, nsmul_eq_mul, a, b, p]
    push_cast
    ring
  · have hLengthNat : 0 < σ.length := by
      simp only [σ, List.length_append, List.length_replicate]
      omega
    have hLength : 0 < (σ.length : ℝ) := by exact_mod_cast hLengthNat
    apply (lt_div_iff₀ hLength).2
    simp only [σ, List.length_append, List.length_replicate, a, b]
    push_cast
    have hN : (0 : ℝ) ≤ n := by positivity
    -- The gap divided by the length is at least (m - 1) / 2.
    calc
      T * (2 * (p : ℝ) + 2) < (((n : ℝ) + 1) / 2) * (2 * (p : ℝ) + 2) :=
        mul_lt_mul_of_pos_right (by linarith only [hn]) (by positivity)
      _ = ((n : ℝ) + 1) * ((p : ℝ) + 1) := by ring
      _ ≤ ((n : ℝ) + 1) * ((p : ℝ) + ((n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hN]) (by positivity)
      _ = _ := by ring

/-- **Two-valued Nicomachean sequences with a large gap.** Write
$\nu(a_1, \dots, a_n) = (a_1 + \dots + a_n)^2 - (a_1^3 + \dots + a_n^3)$ for the Nicomachean defect
of a finite sequence. For every real $\varepsilon > 0$ there are integers $0 < a < b$ and a finite
sequence $\sigma$ whose entries all equal $a$ or $b$, in which both $a$ and $b$ occur, such that
$\nu(\sigma) = 0$ and $(b - a)/L > 1 - \varepsilon$, where $L$ is the length of $\sigma$.

Source: Seon-Hong Kim and Kenneth B. Stolarsky, *Translations and Extensions of the Nicomachean
Identity*, Journal of Integer Sequences 27 (2024), Article 24.6.3, Proposition 4
(`jis-2024-24.6.3-prop-4`). -/
public theorem exists_two_valued_nicomachean_large_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℤ, 0 < a ∧ a < b ∧ ∃ σ : List ℤ, (∀ x ∈ σ, x = a ∨ x = b) ∧ a ∈ σ ∧ b ∈ σ ∧
      nicomacheanNu σ = 0 ∧ 1 - ε < ((b - a : ℤ) : ℝ) / σ.length := by
  obtain ⟨a, b, ha, hab, σ, hvalues, haσ, hbσ, hzero, hgap⟩ :=
    exists_two_valued_nicomachean_gap_gt 1
  exact ⟨a, b, ha, hab, σ, hvalues, haσ, hbσ, hzero, (sub_lt_self 1 hε).trans hgap⟩

end MetaMathlibExt
