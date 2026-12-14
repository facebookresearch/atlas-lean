/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Center
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Tactic.TFAE

/-!
# Center of the general linear group and its action on lines

For a field `F`, `n ≥ 2` and `A ∈ GL_n(F)`, the following are equivalent: `A` is central in
`GL_n(F)`; `A` preserves every one-dimensional subspace of `Fⁿ` (`A v ∈ F v` for every `v`); and
`A = λ I_n` for some nonzero `λ ∈ F`.

Mathlib identifies the center with the invertible scalar matrices
(`Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar`). An endomorphism that maps
every vector to a multiple of itself is a homothety
(`LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent`).

## Main results

* `Matrix.GeneralLinearGroup.tfae_mem_center_preserves_lines_scalar`

## References

* P. J. Cameron, *Notes on finite group theory*, October 2013, §2.3.2, Proposition 2.3.5,
  pp. 58–59, https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf.
-/

@[expose] public section

namespace Matrix.GeneralLinearGroup

/-- **Center of the general linear group and its action on lines.** Let `F` be a field, `n ≥ 2`
and `A ∈ GL_n(F)`. The following are equivalent: `A` lies in the center of `GL_n(F)`; `A`
preserves every one-dimensional subspace of `Fⁿ`, that is, `A v` lies in the span of `v` for every
`v`; and `A = λ I_n` for some nonzero `λ ∈ F`.

Source: P. J. Cameron, *Notes on finite group theory*, October 2013, §2.3.2, Proposition 2.3.5,
pp. 58–59, https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf; the proof is derived here
from Mathlib's description of the center. -/
theorem tfae_mem_center_preserves_lines_scalar {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (A : GL (Fin n) F) :
    List.TFAE [A ∈ Subgroup.center (GL (Fin n) F),
      ∀ v : Fin n → F, (A : Matrix (Fin n) (Fin n) F) *ᵥ v ∈ Submodule.span F {v},
      ∃ c : F, c ≠ 0 ∧ (A : Matrix (Fin n) (Fin n) F) = Matrix.scalar (Fin n) c] := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  tfae_have 1 → 3 := by
    intro h
    obtain ⟨c, hc⟩ := mem_center_iff_val_mem_range_scalar.mp h
    refine ⟨c, fun h0 => ?_, hc.symm⟩
    have h1 : (A : Matrix (Fin n) (Fin n) F) * ((A⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
        1 := by simp
    rw [← hc, h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  tfae_have 3 → 2 := by
    rintro ⟨c, -, hc⟩ v
    rw [hc, Submodule.mem_span_singleton]
    exact ⟨c, by ext i; simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal]⟩
  tfae_have 2 → 1 := by
    intro h
    obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := Matrix.toLin' (A : Matrix (Fin n) (Fin n) F)) fun v hli => by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h v)
        have := (LinearIndependent.pair_iff.mp hli) c (-1) (by
          rw [Matrix.toLin'_apply, ← hc]
          simp)
        exact one_ne_zero (neg_eq_zero.mp this.2)
    refine mem_center_iff_val_mem_range_scalar.mpr ⟨a, ?_⟩
    apply Matrix.toLin'.injective
    rw [ha]
    ext v i
    simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal]
  tfae_finish

end Matrix.GeneralLinearGroup
