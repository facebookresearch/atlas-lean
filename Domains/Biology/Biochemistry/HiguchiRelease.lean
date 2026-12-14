/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Higuchi pseudo-steady-state release from a planar matrix

In Higuchi's planar moving-front model, the cumulative release per unit area
`M(t) = (A - C_s / 2) h(t)` with `M(0) = 0` and `dM/dt = D C_s / h(t)` is
`M(t) = √((2 A - C_s) C_s D t)` (`higuchi_release`).

Source: C. Mircioiu et al., "Mathematical Modeling of Release Kinetics from Supramolecular Drug
Delivery Systems", Pharmaceutics 11(3) (2019), 140, Section 3.1.2, Eq. (29),
https://doi.org/10.3390/pharmaceutics11030140.
-/

@[expose] public section

namespace MathlibExt.Biology.Biochemistry.HiguchiRelease

open Set

/-- **Higuchi pseudo-steady-state release from a planar matrix.** In the planar case of Higuchi's
pseudo-steady-state moving-front model, with loading `A > C_s > 0` and diffusivity `D`, let
the receding dissolution front `h` be continuous on `[0, T]` with `h(0) = 0` and `h(t) > 0` for
`t ∈ (0, T]`, and let the cumulative drug released per unit area,
`M(t) = (A - C_s / 2) h(t)`, satisfy `dM/dt = D C_s / h(t)` on `(0, T)`. Then for every
`t ∈ [0, T]`, `M(t) = √((2 A - C_s) C_s D t)`.

Source: C. Mircioiu, V. Voicu, V. Anuta, A. Tudose, C. Celia, D. Paolino, M. Fresta,
R. Sandulovici and I. Mircioiu, "Mathematical Modeling of Release Kinetics from Supramolecular
Drug Delivery Systems", Pharmaceutics 11(3) (2019), 140, Section 3.1.2 "Steady-State Higuchi's
Moving Boundary Model", Eq. (29), https://doi.org/10.3390/pharmaceutics11030140. -/
public theorem higuchi_release (A C_s D T : ℝ) (hA : C_s < A) (hC_s : 0 < C_s)
    (h : ℝ → ℝ) (hcont : ContinuousOn h (Icc 0 T)) (h0 : h 0 = 0)
    (hpos : ∀ t ∈ Ioc 0 T, 0 < h t)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => (A - C_s / 2) * h s) (D * C_s / h t) t) :
    ∀ t ∈ Icc 0 T, (A - C_s / 2) * h t = Real.sqrt ((2 * A - C_s) * C_s * D * t) := by
  intro t ⟨ht0, htT⟩
  have hk : 0 < A - C_s / 2 := by linarith
  -- `g(s) = M(s)² - (2 A - C_s) C_s D s` has derivative `0` on `(0, T)` and `g(0) = 0`.
  set g : ℝ → ℝ := fun s => ((A - C_s / 2) * h s) ^ 2 - (2 * A - C_s) * C_s * D * s with hg
  have hgt : g t = g 0 := by
    rcases eq_or_lt_of_le ht0 with h00 | hlt
    · rw [← h00]
    have hgc : ContinuousOn g (Icc 0 t) := by
      have hc : ContinuousOn h (Icc 0 t) := hcont.mono (Icc_subset_Icc le_rfl htT)
      exact ((continuousOn_const.mul hc).pow 2).sub (continuousOn_const.mul continuousOn_id)
    have hgd : ∀ x ∈ Ioo 0 t, HasDerivAt g 0 x := by
      intro x ⟨hx0, hxt⟩
      have hxT : x ∈ Ioo 0 T := ⟨hx0, lt_of_lt_of_le hxt htT⟩
      have hhx : h x ≠ 0 := (hpos x ⟨hx0, hxT.2.le⟩).ne'
      have hM := (hderiv x hxT).pow 2
      have hlin : HasDerivAt (fun s : ℝ => (2 * A - C_s) * C_s * D * s)
          ((2 * A - C_s) * C_s * D) x := by
        simpa using (hasDerivAt_id x).const_mul ((2 * A - C_s) * C_s * D)
      convert hM.sub hlin using 1
      field_simp
      ring
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt hgc hgd
    have : (g t - g 0) / (t - 0) = 0 := hc'.symm
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1
    · linarith
    · exact absurd h1 (by linarith)
  have hg0 : g 0 = 0 := by simp [hg, h0]
  have hsq : ((A - C_s / 2) * h t) ^ 2 = (2 * A - C_s) * C_s * D * t := by
    have := hgt.trans hg0
    simp only [hg] at this
    linarith
  have hM0 : 0 ≤ (A - C_s / 2) * h t := by
    rcases eq_or_lt_of_le ht0 with h00 | hlt
    · rw [← h00, h0, mul_zero]
    · exact mul_nonneg hk.le (hpos t ⟨hlt, htT⟩).le
  rw [← hsq, Real.sqrt_sq hM0]

end MathlibExt.Biology.Biochemistry.HiguchiRelease
