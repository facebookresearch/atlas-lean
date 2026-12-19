/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ReplacementSpectralComparison
import Mathlib.Tactic

/-! # A degree-four outer walk reduced to degree three using an even-size cloud

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.5, Problem 4.9(1)–(2), p. 125, asks for the gap and a cubic
family. This example on sixteen ports checks the explicitly different weights of the one
outer and two inner choices, and the parity-safe reflection cloud at size four. -/

open Finset Matrix MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open MathlibExt.Combinatorics.ReplacementSpectral

private abbrev K := ZMod 4
private def outer : RotationMap K K where
  rot p := p.swap
  rot_rot _ := rfl
private abbrev R := replacement outer (reflections 4)
private abbrev Z := outer.zigzag (reflections 4)

private theorem zero_outer : outer.IsNDLambdaGraph 0 := by
  refine ⟨le_rfl, fun x hx ↦ ?_⟩
  have h : outer.adjMatrix *ᵥ x = 0 := by
    funext i; rw [adjMatrix_mulVec_apply]; exact hx
  simp [h]

example : Fintype.card (Option Bool) = 3 ∧ Fintype.card (K × K) = 16 ∧
    0 < 1 - R.walkLambda := by
  obtain ⟨deg, _, hp, hgap⟩ := degree_three 4 outer zero_outer (by norm_num)
  exact ⟨deg, by decide, hp.trans_le hgap⟩

-- A single outside label, and two separate inner moves; here one of them happens to be a loop.
example : R.rot ((1, 0), none) = ((0, 1), none) ∧
    R.rot ((1, 0), some true) = ((1, 0), some true) ∧
    R.rot ((1, 0), some false) = ((1, 1), some false) := by decide +kernel

private def end3 (t : Option Bool × Option Bool × Option Bool) : K × K :=
  (R.rot ((R.rot ((R.rot ((0, 0), t.1)).1, t.2.1)).1, t.2.2)).1

-- Of 27 length-three labels at (0,0), 12 return there; one of the four zig-zag labels returns.
example : (univ.filter fun t ↦ end3 t = (0, 0)).card = 12 ∧
    (univ.filter fun q : Bool × Bool ↦ (Z.rot ((0, 0), q)).1 = (0, 0)).card = 1 := by decide +kernel

example : (R.adjMatrix ^ 3 - Z.adjMatrix) *ᵥ (1 : K × K → ℝ) = (23 : ℝ) • 1 := by
  have e := (cube_remainder outer (reflections 4)).2.2
  norm_num at e; exact e
