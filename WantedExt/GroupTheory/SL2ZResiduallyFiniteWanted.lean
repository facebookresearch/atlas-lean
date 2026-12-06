/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

@[expose] public section

namespace MathlibExt.GroupTheory.SL2ZResiduallyFiniteWanted

open scoped MatrixGroups

/-- The modular group `SL(2, ℤ)` is residually finite. More precisely, every nonidentity
matrix has nonidentity image under entrywise reduction to the finite group `SL(2, ZMod n)`
for some modulus `n ≥ 2`. The modulus is represented by a natural number.

Source: Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg,
summer semester 2022 (version of July 29, 2022), Appendix B, Exercise sheet 6
(May 31, 2022), Exercise 2,
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public theorem_wanted sl2zResiduallyFiniteByReduction :
    Group.ResiduallyFinite SL(2, ℤ) ∧
      ∀ A : SL(2, ℤ), A ≠ 1 → ∃ n : ℕ, 2 ≤ n ∧ Finite SL(2, ZMod n) ∧
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) A ≠ 1

end MathlibExt.GroupTheory.SL2ZResiduallyFiniteWanted
