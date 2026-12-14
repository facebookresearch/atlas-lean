/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# A semisimple Lie algebra acts by zero on a line

Let `𝔤` be a finite-dimensional Lie algebra over a field `K` of characteristic `0` with trivial
solvable radical, and `ρ : 𝔤 → 𝔤𝔩(V)` a representation on a vector space `V` of dimension `1`.
Then `ρ = 0`.

Every endomorphism of `V` is a scalar, so `ρ ⁅x, y⁆ = ⁅ρ x, ρ y⁆ = 0`: the kernel of `ρ` contains
`⁅𝔤, 𝔤⁆`, which is `𝔤` (by Cartan's criterion `𝔤` is the sum of its minimal ideals, which are
non-abelian, and each minimal ideal `I` satisfies `⁅I, I⁆ = I`).

## Main results

* `LieAlgebra.lie_eq_zero_of_finrank_eq_one_of_hasTrivialRadical`

## References

* J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), Chapter I,
  §5, Lemma 5.19 and its proof, p. 52, https://www.jmilne.org/math/CourseNotes/LAG.pdf.
-/

@[expose] public section

namespace LieAlgebra

private theorem lie_top_top_eq_top_aux (K L : Type*) [Field K] [CharZero K] [LieRing L]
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

/-- **A semisimple Lie algebra acts by zero on a line.** Let `K` be a field of characteristic `0`,
`L` a finite-dimensional Lie algebra over `K` with trivial solvable radical, and `V` a
representation of `L` (a Lie module, with `ρ(x)(v) = ⁅x, v⁆`) on a vector space of dimension `1`.
Then `⁅x, v⁆ = 0` for all `x ∈ L` and `v ∈ V`: `ρ` is trivial.

Source: J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013),
Chapter I, §5, Lemma 5.19 and its proof, p. 52, https://www.jmilne.org/math/CourseNotes/LAG.pdf. -/
theorem lie_eq_zero_of_finrank_eq_one_of_hasTrivialRadical (K L V : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasTrivialRadical K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (hV : Module.finrank K V = 1) (x : L) (v : V) : ⁅x, v⁆ = 0 := by
  have hscalar : ∀ y : L, ∃ c : K, ∀ w : V, ⁅y, w⁆ = c • w := fun y => by
    obtain ⟨c, hc, -⟩ :=
      LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hV (LieModule.toEnd K L V y)
    exact ⟨c, fun w => by simpa using congrArg (· w) hc⟩
  have hle : ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ ≤ LieModule.ker K L V := by
    rw [LieSubmodule.lieIdeal_oper_eq_span, LieSubmodule.lieSpan_le]
    rintro _ ⟨y, z, rfl⟩
    rw [SetLike.mem_coe, LieModule.mem_ker]
    intro w
    obtain ⟨a, ha⟩ := hscalar y
    obtain ⟨b, hb⟩ := hscalar z
    rw [lie_lie]
    simp only [ha, hb, smul_comm a b, sub_self]
  have hx : x ∈ LieModule.ker K L V :=
    hle (by rw [lie_top_top_eq_top_aux K L]; exact LieSubmodule.mem_top x)
  exact (LieModule.mem_ker K L V x).mp hx v

end LieAlgebra
