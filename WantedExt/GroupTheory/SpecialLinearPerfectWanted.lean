/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The special linear group is perfect in degree at least three

For every field `F` and every `n ≥ 3`, the commutator subgroup of `SL_n(F)` is the whole group.

## References

* K. Conrad, *Simplicity of PSL_n(F)*, §4, Theorem 4.2, pp. 6–7,
  https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf.
-/

@[expose] public section

namespace WantedExt.GroupTheory.SpecialLinearPerfectWanted

/-- **The special linear group is perfect in degree at least three.** For every field `F` and
every natural number `n ≥ 3`, the commutator subgroup of `SL_n(F)`, the special linear group of
`n × n` matrices over `F`, is all of `SL_n(F)`.

Source: K. Conrad, *Simplicity of PSL_n(F)*, §4, Theorem 4.2, pp. 6–7,
https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf. -/
public theorem_wanted commutator_specialLinearGroup_eq_top (F : Type*) [Field F] (n : ℕ)
    (hn : 3 ≤ n) :
    commutator (Matrix.SpecialLinearGroup (Fin n) F) = ⊤

end WantedExt.GroupTheory.SpecialLinearPerfectWanted
