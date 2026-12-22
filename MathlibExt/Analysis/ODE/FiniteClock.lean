/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! # A finite clock from differential decay of its speed -/

@[expose] public section

open Filter Set
open scoped Topology

namespace MathlibExt.Analysis.ODE

/-- Let `t`, `q` and `v` be real functions of a real parameter and let `k > 0`. If eventually
`t' = q`, `q' = v`, `q ≥ 0` and `v ≤ -k q`, then `t` tends to a finite real limit at infinity.
Indeed, `t` is eventually nondecreasing and `k t + q` is eventually nonincreasing.

Sources: derived from the clock comparison used by X. Duan and S. S. Pilyugin,
*A Chemostat Model with Variable Dilution Rate Due to Biofilm Growth*, arXiv:2411.05213v1,
Eq. (6) and the proof of Lemma 4.2. -/
theorem exists_clock_limit_of_speed_decay {t q v : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (h : ∀ᶠ s in atTop, HasDerivAt t (q s) s ∧ HasDerivAt q (v s) s ∧
      0 ≤ q s ∧ v s ≤ -k * q s) : ∃ L : ℝ, Tendsto t atTop (𝓝 L) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  have ht : MonotoneOn t (Ici a) := monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun s hs ↦ (ha s hs).1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (ha s (interior_subset hs)).1.differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (ha s (interior_subset hs)).1.deriv.symm ▸ (ha s (interior_subset hs)).2.2.1)
  let P (s : ℝ) := k * t s + q s
  have hP (s : ℝ) (hs : a ≤ s) : HasDerivAt P (k * q s + v s) s :=
    ((ha s hs).1.const_mul k).add (ha s hs).2.1
  have hanti : AntitoneOn P (Ici a) := antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun s hs ↦ (hP s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hP s (interior_subset hs)).differentiableAt.differentiableWithinAt) (by
      intro s hs
      rw [(hP s (interior_subset hs)).deriv]
      linarith [(ha s (interior_subset hs)).2.2.2])
  let g (s : ℝ) := t (max a s)
  have hg : Monotone g := fun x y hxy ↦ ht (le_max_left ..) (le_max_left ..) (max_le_max_left a hxy)
  have hb : BddAbove (range g) := by
    refine ⟨P a / k, ?_⟩
    rintro _ ⟨x, rfl⟩
    apply (le_div_iff₀ hk).2
    have h1 := hanti (show a ∈ Ici a from le_rfl) (show max a x ∈ Ici a from le_max_left ..)
      (le_max_left a x)
    change k * t (max a x) + q (max a x) ≤ P a at h1
    change t (max a x) * k ≤ P a
    linarith [(ha (max a x) (le_max_left ..)).2.2.1]
  refine ⟨_, (tendsto_atTop_ciSup hg hb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with x hx
  simp [g, max_eq_right hx]

end MathlibExt.Analysis.ODE
