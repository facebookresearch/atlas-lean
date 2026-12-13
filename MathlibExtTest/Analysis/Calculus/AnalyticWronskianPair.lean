/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.AnalyticWronskianPair
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NormNum

open Set Filter Metric MetaMathlibExt
open scoped Topology

-- Jiří Lebl, Basic Analysis I, v6.3, §4.1, Exercise 4.1.2, p. 160. The book suggests
-- differentiating the reciprocal and applying the chain and product rules. Mathlib packages
-- that argument in the quotient rule; this interval form includes one-sided derivatives.
example {S : Set ℝ} {f g : ℝ → ℝ} {x p q : ℝ} (hf : HasDerivWithinAt f p S x)
    (hg : HasDerivWithinAt g q S x) (hn : g x ≠ 0) :
    HasDerivWithinAt (fun t => f t / g t) ((p * g x - f x * q) / (g x) ^ 2) S x :=
  hf.div hg hn

-- Both functions vanish at the accumulation point; division at that point is not required.
example : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
    wronskian ![(fun z : ℂ => z ^ 2), fun z => Complex.I * z ^ 2] z = 0 := by
  apply (frequently_wronskian_pair_zero_iff isOpen_univ isPreconnected_univ (mem_univ _)
    (fun z _ => by fun_prop) (fun z _ => by fun_prop)).mpr
  exact ⟨-Complex.I, 1, Or.inr one_ne_zero, fun z _ => by ring⟩

-- A single common zero of these independent polynomials does not suffice.
example : ¬ ∃ᶠ z in 𝓝[≠] (0 : ℝ), wronskian ![(fun z : ℝ => z ^ 2), fun z => z ^ 3] z = 0 := by
  intro h
  obtain ⟨A, B, hne, hrel⟩ := (frequently_wronskian_pair_zero_iff (U := univ) isOpen_univ
    isPreconnected_univ (mem_univ _) (fun z _ => by fun_prop) (fun z _ => by fun_prop)).mp h
  have h₁ := hrel 1 (mem_univ _); have h₂ := hrel (-1) (mem_univ _)
  norm_num at h₁ h₂
  rcases hne with ha | hb
  · exact ha (by linarith)
  · exact hb (by linarith)

-- Analyticity cannot be replaced by smoothness: two disjointly supported real bumps have
-- zero Wronskian everywhere but their values at their centers preclude a nontrivial relation.
example : ∃ f g : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧
    (∀ z, wronskian ![f, g] z = 0) ∧ ∀ A B : ℝ, (∀ z, A * f z + B * g z = 0) → A = 0 ∧ B = 0 := by
  let F : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let G : ContDiffBump (3 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨F, G, F.contDiff, G.contDiff, fun z => ?_, fun A B h => ?_⟩
  · have hsep : z ∉ tsupport (F : ℝ → ℝ) ∨ z ∉ tsupport (G : ℝ → ℝ) := by
      rw [F.tsupport_eq, G.tsupport_eq]; simp only [mem_closedBall, Real.dist_eq, F, G, sub_zero]
      by_contra! h; linarith [(abs_le.mp h.1).2, (abs_le.mp h.2).1]
    simp only [wronskian, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.val_zero, Fin.val_one, iteratedDeriv_zero,
      iteratedDeriv_one]
    rcases hsep with h | h
    · have he := notMem_tsupport_iff_eventuallyEq.mp h
      simp [he.self_of_nhds, he.deriv_eq]
    · have he := notMem_tsupport_iff_eventuallyEq.mp h
      simp [he.self_of_nhds, he.deriv_eq]
  · have hf₀ := F.one_of_mem_closedBall (x := 0) (mem_closedBall_self F.rIn_pos.le)
    have hg₃ := G.one_of_mem_closedBall (x := 3) (mem_closedBall_self G.rIn_pos.le)
    have hf₃ := F.zero_of_le_dist (x := 3) (by norm_num [F, Real.dist_eq])
    have hg₀ := G.zero_of_le_dist (x := 0) (by norm_num [G, Real.dist_eq])
    exact ⟨by simpa [hf₀, hg₀] using h 0, by simpa [hf₃, hg₃] using h 3⟩
