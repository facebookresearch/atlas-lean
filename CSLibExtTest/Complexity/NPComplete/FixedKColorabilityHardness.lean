/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FixedKColorabilityHardness
public import CSLibExt.Computability.Complexity.Karp.ColorComplete

/-! # 3-COLOR reduces to GRAPH K-COLORABILITY for every fixed K ≥ 4: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.FixedKColorability

-- The theorem, in the form stated for the problem.
example (k : ℕ) (hk : 4 ≤ k) :
    Cslib.Complexity.PolyManyOneRed Cslib.Complexity.Karp.col3Dec (fixedKColorabilityDec k) :=
  col3Dec_polyManyOneRed_fixedKColorability k hk

-- Four colors.
example :
    Cslib.Complexity.PolyManyOneRed Cslib.Complexity.Karp.col3Dec (fixedKColorabilityDec 4) :=
  col3Dec_polyManyOneRed_fixedKColorability 4 le_rfl

-- With 3-COLOR's NP-hardness, the problem for every fixed `k ≥ 4` is NP-hard.
example (k : ℕ) (hk : 4 ≤ k) : Cslib.Complexity.NPHard (fixedKColorabilityDec k) :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.Karp.col3Dec_npHard
    (col3Dec_polyManyOneRed_fixedKColorability k hk)

#print axioms col3Dec_polyManyOneRed_fixedKColorability

end
