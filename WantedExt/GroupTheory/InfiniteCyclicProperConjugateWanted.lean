/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.GroupTheory.SubgroupConjugates

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteCyclicProperConjugateWanted

open scoped Pointwise Matrix

/-- **An infinite cyclic subgroup properly containing a conjugate.** In the group of invertible
`2 × 2` rational matrices, the subgroup `H` of matrices `!![1, k; 0, 1]` with `k : ℤ` is
isomorphic to the additive group of integers; for `d = !![5, 0; 0, 1]`, the conjugate `d H d⁻¹`
lies strictly inside `H`, whereas `d⁻¹ H d` is not contained in `H`.

Source: J. S. Milne, Group Theory, version 4.01 (2025), Chapter 1, Example 1.33, p. 19,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted infinite_cyclic_proper_conjugate :
    ∃ (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ))
      (d : Matrix.GeneralLinearGroup (Fin 2) ℚ),
      (∀ g, g ∈ H ↔ ∃ k : ℤ, (g : Matrix (Fin 2) (Fin 2) ℚ) = !![1, (k : ℚ); 0, 1]) ∧
      (d : Matrix (Fin 2) (Fin 2) ℚ) = !![5, 0; 0, 1] ∧
      Nonempty (↥H ≃* Multiplicative ℤ) ∧
      ConjAct.toConjAct d • H < H ∧
      ¬ (ConjAct.toConjAct d⁻¹ • H ≤ H)

end MathlibExt.GroupTheory.InfiniteCyclicProperConjugateWanted
