/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.LacunaryUnionDilation
import Mathlib.Tactic.Linarith

/-! # A common dilation for powers of two and their successors -/

namespace MathlibExtTest.LacunaryUnionDilation

open MetaMathlibExt

private def shifted (i : Fin 2) : Set ℕ := Set.range fun n : ℕ => 2 ^ n + i.val

private lemma lacunary (i : Fin 2) : IsLacunarySet (shifted i) := by
  refine ⟨_, ⟨fun n => by positivity, (3 / 2 : ℝ), by norm_num, ?_⟩, rfl⟩
  intro n
  have low : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have offset : (i.val : ℝ) ≤ 1 := by exact_mod_cast (show i.val ≤ 1 by omega)
  push_cast; rw [pow_succ]; linarith

-- One α and one positive separation work for both sequences, although the
-- ratio of 2^n+1 to 2^n gets arbitrarily close to one.
example : ∃ α δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ i : Fin 2,
    δ ≤ |α * ((2 ^ n + i.val : ℕ) : ℝ) - round (α * ((2 ^ n + i.val : ℕ) : ℝ))| := by
  obtain ⟨α, δ, pos, eqn⟩ := lacunary_union_avoids_integers 2 (by decide) shifted lacunary
  refine ⟨α, δ, pos, ?_⟩; intro n i; rw [← eqn]
  apply csInf_le
  · exact ⟨0, fun _ ⟨s, _, eq⟩ => eq ▸ abs_nonneg _⟩
  · exact ⟨_, Set.mem_iUnion.mpr ⟨i, ⟨n, rfl⟩⟩, rfl⟩

example (q : ℝ) (hq : 1 < q) : ∃ n : ℕ, ((2 ^ n + 1 : ℕ) : ℝ) < q * (2 : ℝ) ^ n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (q - 1)) (by norm_num : (1 : ℝ) < 2)
  have h := (div_lt_iff₀ (by linarith : 0 < q - 1)).mp hn
  refine ⟨n, ?_⟩; push_cast; linarith

-- One explicit dilation of the two sequences is 1/7. Powers of two modulo seven cycle
-- through 1, 2 and 4, and their successors also stay nonzero modulo seven.
example (n : ℕ) (i : Fin 2) (z : ℤ) :
    (1 / 7 : ℝ) ≤ |(1 / 7 : ℝ) * ((2 ^ n + i.val : ℕ) : ℝ) - z| := by
  have residues (m : ℕ) : 2 ^ m % 7 = 1 ∨ 2 ^ m % 7 = 2 ∨ 2 ^ m % 7 = 4 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h | h | h <;> rw [h] <;> decide
  let s := 2 ^ n + i.val
  have nz : s % 7 ≠ 0 := by
    dsimp [s]; have hi := i.isLt; rcases residues n with h | h | h <;> omega
  have nz' : (s : ℤ) % 7 ≠ 0 := by exact_mod_cast nz
  have sep : (1 : ℤ) ≤ |(s : ℤ) - 7 * z| := by
    by_contra! small; have eq := Int.abs_lt_one_iff.mp small; omega
  have realSep : (1 : ℝ) ≤ |(s : ℝ) - 7 * (z : ℝ)| := by exact_mod_cast sep
  calc (1 / 7 : ℝ) ≤ |((s : ℝ) - 7 * z) / 7| := by
         rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 7)]; linarith
       _ = _ := by dsimp [s]; congr 1; ring

end MathlibExtTest.LacunaryUnionDilation
