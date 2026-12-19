/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.ReflectedGridSums

open Set Filter BoxIntegral BoxIntegral.unitPartition ReflectedGridSums
open scoped Topology

private abbrev square : Box (Fin 2) := ⟨-1, 1, fun _ => by norm_num⟩
private theorem lattice_square : hasIntegralVertices square := ⟨-1, 1, by simp, by simp⟩
local notation "RI" => IntegrationParams.Riemann
local notation "V" => BoxAdditiveMap.volume

-- Jiří Lebl, Basic Analysis II, v6.3, §10.1, Exercise 10.1.13, p. 102, https://www.jirka.org/ra/.
-- The square is closed for tag evaluation, so no oddness away from that square is required.
example (f : (Fin 2 → ℝ) → ℝ) (hf : Integrable square RI f V)
    (ho : ∀ x ∈ Icc (-1 : Fin 2 → ℝ) 1, f x = -f (-x)) : integral square RI f V = 0 := by
  apply HasIntegral.integral_eq
  apply hasIntegral_zero Finset.univ lattice_square (fun _ _ => rfl) hf
  intro x hx; simp only [Finset.mem_univ, ↓reduceIte]
  change f (-x) = -f x; exact (neg_eq_iff_eq_neg.mpr (ho x hx)).symm

-- Reflect the first axis only. A continuous function odd in x₀ need not be odd under
-- simultaneous negation: x₀*x₁ is an example.
example : HasIntegral square RI (fun x => x 0 * x 1) V 0 := by
  have hc : Continuous (fun x : Fin 2 → ℝ => x 0 * x 1) := by fun_prop
  apply hasIntegral_zero {0} lattice_square (fun _ _ => rfl)
    (integrable_of_continuousOn RI hc.continuousOn MeasureTheory.volume)
  intro x _; simp

private abbrev interval : Box (Fin 1) := ⟨-1, 1, fun _ => by norm_num⟩

-- The right-endpoint sum for x is strictly positive even though x is odd. Reindexing gives
-- the *opposite* left-endpoint sum, not zero for every choice of offset.
example (m : ℕ) [NeZero m] : 0 < ∑ ν ∈ admissibleIndex m interval, ((ν 0 : ℝ) + 1) / m := by
  classical
  have h := reflected_sum (B := interval) Finset.univ (fun _ _ => rfl) m
    (fun _ => 1) (fun x => x 0)
  simp only [Finset.mem_univ, ↓reduceIte, sub_self, add_zero, Finset.sum_neg_distrib] at h
  have hn : (admissibleIndex m interval).Nonempty := by
    refine ⟨0, mem_admissibleIndex_iff.mpr (Box.le_iff_bounds.mpr ⟨?_, ?_⟩)⟩
    · intro i; change -(1 : ℝ) ≤ ((0 : ℤ) : ℝ) / m; simp
    · intro i; change (((0 : ℤ) : ℝ) + 1) / m ≤ 1
      have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_neZero m
      simpa using (div_le_one (by positivity : (0 : ℝ) < m)).mpr hm
  have hp : 0 < (admissibleIndex m interval).card * (1 / (m : ℝ)) := by
    exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hn))
      (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_neZero m)))
  simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h ⊢; linarith

-- Discontinuous functions are allowed in the convergence result if Riemann integrable. This
-- specializes to the existing upper-corner tags, so they need not converge to a midpoint.
example {B : Box (Fin 2)} (hB : hasIntegralVertices B) (f : (Fin 2 → ℝ) → ℝ) {v : ℝ}
    (hf : HasIntegral B RI f V v) : Tendsto (fun n : ℕ =>
      (∑ ν ∈ admissibleIndex (n + 1) B, f (tag (n + 1) ν)) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 v) := by
  simpa using tendsto_tagged_grid hB hf (fun n => tag (n + 1))
    (fun n ν _ => Box.coe_subset_Icc (tag_mem (n + 1) ν))
