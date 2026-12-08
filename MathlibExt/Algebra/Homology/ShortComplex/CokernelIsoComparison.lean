/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Cokernel comparisons between short exact sequences

Isomorphisms on the first two actual objects of short exact sequences
induce the native isomorphism between their cokernel objects. The third
map is this isomorphism by uniqueness of the cokernel factorization.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- The third actual map is invertible when a short exact comparison is invertible on its sources. -/
theorem isIso₃_of_shortExact_of_isIso₁₂ {S T : ShortComplex C}
    (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    [IsIso φ.τ₁] [IsIso φ.τ₂] : IsIso φ.τ₃ := by
  let a : Arrow.mk S.f ≅ Arrow.mk T.f :=
    Arrow.isoMk (asIso φ.τ₁) (asIso φ.τ₂) φ.comm₁₂
  let e := CokernelCofork.mapIsoOfIsColimit hS.gIsCokernel hT.gIsCokernel a
  letI : Epi S.g := hS.epi_g
  have he : φ.τ₃ = e.hom := by
    apply (cancel_epi S.g).mp
    rw [φ.comm₂₃]
    change φ.τ₂ ≫ T.g = S.g ≫ CokernelCofork.mapOfIsColimit hS.gIsCokernel
      (CokernelCofork.ofπ T.g T.zero) a.hom
    rw [CokernelCofork.π_mapOfIsColimit]
    rfl
  rw [he]
  infer_instance

end CategoryTheory.ShortComplex
