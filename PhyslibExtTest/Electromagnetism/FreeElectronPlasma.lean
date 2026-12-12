/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Electromagnetism.FreeElectronPlasma
import Mathlib.Tactic.NormNum

/-!
# Checks for a free-electron plasma

A gas with plasma frequency three exercises both real polarizations, the cutoff, and both signs.

## i. Overview

Use `N = 4`, `q = 3`, `m = ε = c = 2`. At driving frequency five the wavenumbers are `±2`.

## ii. Key results

The negative real root solves the field equations; a wrong wavenumber does not.

## iii. Table of contents

- A. Nonzero transverse fields and boundary cases

## iv. References

- Feynman, Leighton and Sands, *The Feynman Lectures on Physics*, Vol. II, §§7-3 and 32-6–7.
-/

@[expose] public section

open PhyslibExt.Electromagnetism.FreeElectronPlasma Complex

/-! ## A. Nonzero transverse fields and boundary cases -/

private def gas : Gas := ⟨⟨4, by norm_num⟩, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩

private def light : SpeedOfLight := ⟨2, by norm_num⟩

private lemma plasma : gas.slab.ω = 3 := by
  rw [plasma_frequency]
  norm_num [gas, Real.sqrt_eq_iff_mul_self_eq]

private def pol (i : Fin 2) : ℂ := if i = 0 then I else 1

private lemma pol_ne : pol ≠ 0 := by
  intro h
  simpa [pol] using congrFun h 0

example {s E : ℝ → ℝ} (hs : Differentiable ℝ s) (hE : Differentiable ℝ E)
    (hs₀ : s 0 = 0) (hE₀ : E 0 = 0) (h : ∀ x, 2 * deriv E x = 12 * deriv s x) (x : ℝ) :
    E x = 6 * s x := by
  have eq := slab_field_of_gauss gas hs hE hs₀ hE₀ (by norm_num [gas]; exact h) x
  calc E x = 4 * 3 * s x / 2 := eq
       _ = 6 * s x := by ring

example : TransverseSolution gas light 5 (-2) pol := by
  rw [transverseSolution_iff gas light (by norm_num) _ pol_ne, plasma]
  norm_num [light]

example : ¬ TransverseSolution gas light 5 1 pol := by
  rw [transverseSolution_iff gas light (by norm_num) _ pol_ne, plasma]
  norm_num [light]

example (k : ℂ) : TransverseSolution gas light 3 k pol ↔ k = 0 := by
  rw [transverseSolution_iff gas light (by norm_num) _ pol_ne]
  simpa [plasma] using propagating_roots gas light (ν := 3) (by rw [plasma]) k

example : wave 2 (-I) 1 0 1 = Real.exp (-1) := by
  simpa [wave] using imaginary_wave 2 (-1) 1 0 1

example : ¬ ∃ M : ℝ, ∀ t z, 0 < z → |wave 2 I I t z| ≤ M := by
  have h := (bounded_evanescent_branch (ν := 2) (b := 1) (by norm_num) (by norm_num) I_ne_zero).2
  simpa using h.not.mpr (by norm_num)

example : HasDerivAt (fun k : ℝ => Real.sqrt (9 + 4 * k ^ 2)) (-(8 / 5)) (-2) := by
  have h := propagating_velocities gas light (ν := 5) (k := -2) (by norm_num) (by norm_num)
    (by rw [plasma]; norm_num [light])
  convert h.2.1 using 1 <;> norm_num [plasma, light]
