/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Connected.ComplexAlgebraicDetours.Parabolas
import MathlibExt.Topology.Connected.ComplexAlgebraicDetours.Proper
import MathlibExt.Topology.Connected.ComplexAlgebraicDetours.Length
import Mathlib.Tactic

/-!
# Parameter endpoints, both legs, and nonlinear algebraic obstacles
-/

noncomputable section
open Set Metric AffineMap MvPolynomial Topology.ComplexAlgebraicDetours
namespace ComplexAlgebraicDetourTest

example (t : ℝ) : (0 : ℂ) ∈ track t ∧ (1 : ℂ) ∈ track t :=
  ⟨Or.inl (left_mem_segment ..), Or.inr (left_mem_segment ..)⟩
example (t : ℝ) : (⟨1 / 4, 3 / 2⟩ : ℂ) ∈ track t ↔ t = 3 := by
  rw [hit_iff (by intro e; have k := congrArg Complex.re e; norm_num at k)
    (by intro e; have k := congrArg Complex.re e; norm_num at k)]; norm_num
example (t : ℝ) : (⟨3 / 4, -1⟩ : ℂ) ∈ track t ↔ t = -2 := by
  rw [hit_iff (by intro e; have k := congrArg Complex.re e; norm_num at k)
    (by intro e; have k := congrArg Complex.re e; norm_num at k)]; norm_num
example (t : ℝ) : (Complex.I : ℂ) ∉ track t := by
  have ne : Complex.I ≠ 1 := by intro e; have k := congrArg Complex.re e; norm_num at k
  rw [hit_iff Complex.I_ne_zero ne]; simp
example (I : Ideal (MvPolynomial (Fin 2) ℂ)) (x : Fin 2 → ℂ) (h : x ∉ zeroLocus ℂ I) :
    (lineMap (k := ℂ) x x ⁻¹' zeroLocus ℂ I) = ∅ := by ext w; simp [h]
example (h : ℝ) (z : Fin 2 → ℂ) :
    z ∈ zeroLocus ℂ (parabola h) ↔ z 0 ^ 2 - z 1 = peak h ^ 2 := parabola_read h z
example : blocked (fun h : range ((↑) : ℚ → ℝ) => parabola h.val)
    ![0, 0] ![1, 0] = range ((↑) : ℚ → ℝ) := (prescribed _).2
example : (blocked (fun h : range ((↑) : ℚ → ℝ) => parabola h.val) ![0, 0] ![1, 0]).Countable := by
  rw [(prescribed _).2]; exact countable_range _
example : Dense (blocked (fun h : range ((↑) : ℚ → ℝ) => parabola h.val) ![0, 0] ![1, 0]) := by
  rw [(prescribed _).2]; exact Rat.denseRange_cast
example (I : Empty → Ideal (MvPolynomial (Fin 2) ℂ)) (x y : Fin 2 → ℂ) : blocked I x y = ∅ := by
  ext t; simp [blocked]
example : ¬ IsPathConnected (⋃ _ : Unit, zeroLocus ℂ (⊥ : Ideal (MvPolynomial (Fin 1) ℂ)))ᶜ := by
  simp [isPathConnected_iff]
example (t : ℝ) (x : ℂ) : dist x (bend x x t) + dist (bend x x t) x = 0 := by
  rw [length_factor]; simp
example {n : ℕ} (x y : Fin n → ℂ) : dist x (bend x y 0) + dist (bend x y 0) y = dist x y := by
  rw [length_factor]; simp
example (n : ℕ) (I : ℕ → Ideal (MvPolynomial (Fin n) ℂ)) (x y : ℕ → Fin n → ℂ)
    (hx : ∀ j i, x j ∉ zeroLocus ℂ (I i)) (hy : ∀ j i, y j ∉ zeroLocus ℂ (I i)) :
    ∃ t ∈ Ioo (-1 : ℝ) 0, ∀ j, range (detour (x j) (y j) t) ⊆ (⋃ i, zeroLocus ℂ (I i))ᶜ :=
  choose_height I x y hx hy isOpen_Ioo (nonempty_Ioo.mpr (by norm_num))

end ComplexAlgebraicDetourTest
