/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeQuasiIso

/-!
# Direct clients of original cone quasi-isomorphism gluing

The clients retain the actual original vertex maps, square homotopy,
cone projections, summand component maps, and strict-square specialization.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace MappingConeQuasiIsoClients

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
variable (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
variable (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂)) (ha : QuasiIso a) (hb : QuasiIso b)

example (j : ℤ) :
    (CochainComplex.mappingCone.mapOfHomotopy H).f j =
      (CochainComplex.mappingCone.fst φ₁).1.v j (j + 1) rfl ≫
          (a.f (j + 1) ≫ (CochainComplex.mappingCone.inl φ₂).v (j + 1) j (by omega) +
            H.hom (j + 1) j ≫ (CochainComplex.mappingCone.inr φ₂).f j) +
        (CochainComplex.mappingCone.snd φ₁).v j j (add_zero j) ≫
          b.f j ≫ (CochainComplex.mappingCone.inr φ₂).f j :=
  CochainComplex.mappingCone.mapOfHomotopy_f H j

example : CochainComplex.mappingCone.inr φ₁ ≫
    CochainComplex.mappingCone.mapOfHomotopy H = b ≫ CochainComplex.mappingCone.inr φ₂ :=
  CochainComplex.mappingCone.triangleMapOfHomotopy_comm₂ H

example : QuasiIso (CochainComplex.mappingCone.mapOfHomotopy H) :=
  CochainComplex.mappingCone.quasiIso_mapOfHomotopy H ha hb

example (comm : φ₁ ≫ b = a ≫ φ₂) :
    QuasiIso (CochainComplex.mappingCone.map φ₁ φ₂ a b comm) :=
  CochainComplex.mappingCone.quasiIso_map φ₁ φ₂ a b comm ha hb

end MappingConeQuasiIsoClients

end
