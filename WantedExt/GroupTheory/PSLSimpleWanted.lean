/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Simplicity of the projective special linear group in degree at least three

For every field `F` and every `n ≥ 3`, the projective special linear group `PSL_n(F)`, the
quotient of `SL_n(F)` by its center (Mathlib's `Matrix.ProjectiveSpecialLinearGroup`), is a
simple group.

## References

* K. Conrad, *Simplicity of PSL_n(F)*, §1, p. 1, and §4, pp. 5–9,
  https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf.
-/

@[expose] public section

namespace WantedExt.GroupTheory.PSLSimpleWanted

/-- **Simplicity of the projective special linear group in degree at least three.** For every
field `F` and every natural number `n ≥ 3`, the projective special linear group `PSL_n(F)`, the
quotient of the special linear group of `n × n` matrices over `F` by its center, is simple.

Source: K. Conrad, *Simplicity of PSL_n(F)*, §1, p. 1, and §4, pp. 5–9, especially the
reduction after (4.1), p. 6, https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf. -/
public theorem_wanted isSimpleGroup_projectiveSpecialLinearGroup (F : Type*) [Field F] (n : ℕ)
    (hn : 3 ≤ n) :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin n) F)

end WantedExt.GroupTheory.PSLSimpleWanted
