/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.CellProbe

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

universe u

/-- **Static cell-probe structure with space `S` and query time `t`.** For a static data
structure problem `f : D × Q → A`, the type of `x : (D → Memory S w) × (Q → Program S w A)`
such that `S ≤ 2 ^ w` (one `w`-bit cell holds the address of any cell) and, for every input
`d` and query `q`, running the query program on the preprocessed memory probes at most `t`
cells and returns `f (d, q)`: `((x.2 q).run (x.1 d)).probes ≤ t ∧ ((x.2 q).run (x.1 d)).result = f
(d, q)`.
Adaptive probing with all other computation free is via `Program.run`.

Sources: A. C. Yao, "Should Tables Be Sorted?", Journal of the ACM 28(3) (1981);
K. G. Larsen, "Higher Cell Probe Lower Bounds for Evaluating Polynomials", FOCS (2012). -/
def_wanted staticCellProbeStructure (D Q A : Type u) (f : D × Q → A) (S w t : Nat) : Type u

end Cslib.Algorithms.Lean.CellProbe
