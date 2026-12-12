/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! Scalar extension preserves joins of subalgebras when the ranges are regarded
as subalgebras over the new coefficient ring. In particular the empty join is
exactly the coefficient subalgebra, without any flatness assumption. -/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {R S A : Type*} [CommSemiring R] [CommSemiring S] [Semiring A]
  [Algebra R S] [Algebra R A]

local notation "extRange[" P "]" => AlgHom.range (map (AlgHom.id S S) (Subalgebra.val P))

private theorem range_le_iff (P : Subalgebra R A) (Q : Subalgebra S (S ⊗[R] A)) :
    extRange[P] ≤ Q ↔ P ≤ (Q.restrictScalars R).comap (includeRight (R := R) (A := S)) := by
  constructor
  · intro h x hx
    exact h ⟨(1 : S) ⊗ₜ[R] (⟨x, hx⟩ : P), rfl⟩
  · intro h y hy
    obtain ⟨z, rfl⟩ := hy
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact Q.add_mem ha hb
    | tmul s x =>
      change map (AlgHom.id S S) P.val (s ⊗ₜ[R] x) ∈ Q
      rw [map_tmul, AlgHom.id_apply]
      change s ⊗ₜ[R] (x : A) ∈ Q
      have hmul : algebraMap S (S ⊗[R] A) s * ((1 : S) ⊗ₜ[R] (x : A)) = s ⊗ₜ[R] (x : A) := by
        change (s ⊗ₜ[R] (1 : A)) * ((1 : S) ⊗ₜ[R] (x : A)) = _
        rw [tmul_mul_tmul, mul_one, one_mul]
      rw [← hmul]
      exact Q.mul_mem (Q.algebraMap_mem s) (h x.property)

/-- The scalar-extension range is generated over the new coefficient ring by the
right-inclusion images of the original subalgebra. -/
theorem range_map_id_subtype_eq_adjoin (P : Subalgebra R A) :
    extRange[P] = Algebra.adjoin S (includeRight (R := R) (A := S) '' (P : Set A)) := by
  apply le_antisymm
  · apply (range_le_iff P _).2
    intro x hx
    exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  · apply Algebra.adjoin_le
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(1 : S) ⊗ₜ[R] (⟨x, hx⟩ : P), rfl⟩

/-- The literal tensor inclusion ranges preserve arbitrary indexed joins as
`S`-subalgebras, including the join of an empty family. -/
theorem range_map_id_subtype_iSup {ι : Sort*} (P : ι → Subalgebra R A) :
    extRange[⨆ i, P i] = ⨆ i, extRange[P i] :=
  (show GaloisConnection (fun P : Subalgebra R A ↦ extRange[P])
    (fun Q ↦ (Q.restrictScalars R).comap (includeRight (R := R) (A := S))) from range_le_iff).l_iSup

/-- Extending the bottom subalgebra gives the bottom `S`-subalgebra, which
contains all of the new coefficients. -/
theorem range_map_id_subtype_bot : extRange[(⊥ : Subalgebra R A)] = ⊥ :=
  (show GaloisConnection (fun P : Subalgebra R A ↦ extRange[P])
    (fun Q ↦ (Q.restrictScalars R).comap (includeRight (R := R) (A := S))) from range_le_iff).l_bot

end Algebra.TensorProduct
