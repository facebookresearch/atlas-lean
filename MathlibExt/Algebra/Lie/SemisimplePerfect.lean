/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Killing

/-!
# A semisimple Lie algebra equals its derived algebra

Let `𝔤` be a finite-dimensional Lie algebra over a field `K` of characteristic `0` whose solvable
radical is trivial (`LieAlgebra.HasTrivialRadical`). Then `⁅𝔤, 𝔤⁆ = 𝔤`.

By Cartan's criterion its Killing form is non-degenerate
(`LieAlgebra.HasTrivialRadical.instIsKilling`), so `𝔤` is the sum of its minimal ideals, which are
non-abelian (`LieAlgebra.IsKilling.instSemisimple`). For a minimal ideal `I`, `⁅I, I⁆` is a nonzero
ideal contained in `I`, hence equal to `I`, and `I = ⁅I, I⁆ ≤ ⁅𝔤, 𝔤⁆`.

## Main results

* `LieAlgebra.lie_top_top_eq_top_of_hasTrivialRadical`

## References

* J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), Chapter I,
  §4, Corollary 4.19, p. 45, https://www.jmilne.org/math/CourseNotes/LAG.pdf.
-/

@[expose] public section

namespace LieAlgebra

/-- **A semisimple Lie algebra equals its derived algebra.** Let `K` be a field of characteristic
`0` and `L` a finite-dimensional Lie algebra over `K` with trivial solvable radical. Then the ideal
`⁅L, L⁆` spanned by all brackets is all of `L`.

Source: J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013),
Chapter I, §4, Corollary 4.19 and its proof, p. 45,
https://www.jmilne.org/math/CourseNotes/LAG.pdf; the proof is derived here. -/
theorem lie_top_top_eq_top_of_hasTrivialRadical (K L : Type*) [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [HasTrivialRadical K L] :
    ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤ := by
  refine eq_top_iff.mpr ((IsSemisimple.sSup_atoms_eq_top (R := K) (L := L)).symm.le.trans
    (sSup_le fun I hI => ?_))
  have hII : ⁅I, I⁆ = I := by
    rcases hI.le_iff.mp (LieSubmodule.lie_le_right I I) with h | h
    · exact absurd ((LieSubmodule.lie_abelian_iff_lie_self_eq_bot I).mpr h)
        (IsSemisimple.non_abelian_of_isAtom I hI)
    · exact h
  calc I = ⁅I, I⁆ := hII.symm
    _ ≤ ⁅⊤, ⊤⁆ := LieSubmodule.mono_lie le_top le_top

end LieAlgebra
