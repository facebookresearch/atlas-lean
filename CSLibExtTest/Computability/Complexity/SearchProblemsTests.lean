/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.SearchProblems -- shake: keep (anonymous theorem consumers)

/-! Search problems, `FP` and `FNP`, and the theorem that `FP = FNP` exactly when `P = NP`. -/

open Cslib.Complexity Cslib.SearchProblemsWanted

example : FP = FNP ↔ P = NP := fp_eq_fnp_iff_p_eq_np

-- `FP` is a subclass of `FNP` by definition.
example : FP ⊆ FNP := fun _ hR => hR.1

-- If `P = NP`, every search problem has a polynomial-time solver.
example (h : P = NP) (R : SearchRel) (hR : R ∈ FNP) : IsFPSolvable R :=
  ((fp_eq_fnp_iff_p_eq_np.2 h).symm ▸ hR : R ∈ FP).2

-- If `FP = FNP`, every language of `NP` is decidable in polynomial time.
example (h : FP = FNP) : NP ⊆ P := (fp_eq_fnp_iff_p_eq_np.1 h).symm.subset

-- The encoding of solver outputs: `none` is empty and `some y` is `false` before `y`.
example : MetaMathlibExt.BitstringEncoding.bitEncode (none : Option (List Bool)) = [] := rfl

example : MetaMathlibExt.BitstringEncoding.bitEncode (some [true] : Option (List Bool)) =
    [false, true, true, false] := rfl
