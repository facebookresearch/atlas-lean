/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Boolean
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.SudokuStructure

/-!
# Programming the Sudoku puzzle

Section 7 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024): Sudoku solutions with good columns are encoded, via the projective
duality between non-vertical lines of the board and points of `ℤ²`, as a weakly expressible
property of tuples of functions on `ℤ² × (ℤ/2ℤ)³`. Combined with Theorem 7.8 this gives an
aperiodic weakly expressible property (Theorem 4.16).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

/-- **Weakly expressing aperiodicity** (Greenfeld–Tao, Theorem 4.16, with `G₁ = (ℤ/2ℤ)³`): some
weakly expressible property of tuples of functions `ℤ² × (ℤ/2ℤ)³ → ℤ/2^Mℤ` is aperiodic. -/
theorem exists_weaklyExpressible_aperiodic :
    ∃ (W : Type) (_ : Fintype W) (M : ℕ) (P : (BGroup → W → ZMod (2 ^ M)) → Prop),
      WeaklyExpressible P ∧ IsAperiodicProperty P := by
  sorry

end MathlibExt.Combinatorics.PeriodicTiling
