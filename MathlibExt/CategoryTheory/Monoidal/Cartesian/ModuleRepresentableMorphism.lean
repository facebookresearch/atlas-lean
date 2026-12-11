/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleRepresentable

/-!
# Maps of represented module presheaves

A morphism of module presheaves with actual representations determines a carrier arrow by its
value at the source identity point. Its values at all other parameter objects follow by naturality,
and the component linearity supplies the internal linearity laws. Scalar and module value
universes are independent of the category universes.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped AddMonObj MonObj RingObj ModuleObj

namespace CategoryTheory.ModuleObj

universe wM wR v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R M N : C) (A : Cᵒᵖ ⥤ RingCat.{wR}) (P Q : PresheafOfModules.{wM} A)
  (α : (A ⋙ forget RingCat).RepresentableBy R)
  (β : (P.presheaf ⋙ forget Ab).RepresentableBy M)
  (ρ : (Q.presheaf ⋙ forget Ab).RepresentableBy N)

omit [CartesianMonoidalCategory C] [BraidedCategory C] in
/-- For a morphism `φ : P ⟶ Q` of module presheaves over `A` with carrier representations
`β : (P.presheaf ⋙ forget Ab).RepresentableBy M` and
`ρ : (Q.presheaf ⋙ forget Ab).RepresentableBy N` in an ordinary category, the carrier arrow
`M ⟶ N` is `ρ⁻¹(φ_M(β(𝟙 M)))`. -/
def representedModuleHom (φ : P ⟶ Q) : M ⟶ N :=
  let t : P.presheaf ⟶ Q.presheaf := (PresheafOfModules.toPresheaf A).map φ
  ρ.homEquiv'.symm (t.app (op M) (β.homEquiv' (𝟙 M)))

omit [CartesianMonoidalCategory C] [BraidedCategory C] in
/-- For `φ : P ⟶ Q` over `A` with carrier representations `β,ρ` in an ordinary category and
`x : X ⟶ M`, the represented arrow satisfies
`ρ(x ≫ representedModuleHom φ) = φ_X(β(x))`. -/
lemma homEquiv_comp_representedModuleHom (φ : P ⟶ Q) {X : C} (x : X ⟶ M) :
    let t : P.presheaf ⟶ Q.presheaf := (PresheafOfModules.toPresheaf A).map φ
    ρ.homEquiv' (x ≫ representedModuleHom M N A P Q β ρ φ) =
      t.app (op X) (β.homEquiv' x) := by
  let t : P.presheaf ⟶ Q.presheaf := (PresheafOfModules.toPresheaf A).map φ
  change ρ.homEquiv' (x ≫ ρ.homEquiv'.symm (t.app (op M) (β.homEquiv' (𝟙 M)))) =
    t.app (op X) (β.homEquiv' x)
  rw [ρ.homEquiv'_comp, Equiv.apply_symm_apply]
  have h : β.homEquiv' x = P.presheaf.map x.op (β.homEquiv' (𝟙 M)) := by
    simpa using β.homEquiv'_comp x (𝟙 M)
  rw [h, NatTrans.naturality_apply]

/-- For a ring presheaf `A` represented by `R` and `A`-module presheaves `P,Q` represented by
`M,N` in a braided Cartesian category, the internal linear map of `φ : P ⟶ Q` from
`catOfRepresentableBy R M A P α β` to `catOfRepresentableBy R N A Q α ρ` has carrier
`ρ⁻¹(φ_M(β(𝟙 M)))`. Scalar and module value universes are independent. -/
def homOfRepresentableBy (φ : P ⟶ Q) :
    letI := RingObj.ofRepresentableBy R A α
    catOfRepresentableBy R M A P α β ⟶ catOfRepresentableBy R N A Q α ρ := by
  letI := RingObj.ofRepresentableBy R A α
  letI := ofRepresentableBy R M A P α β
  letI := ofRepresentableBy R N A Q α ρ
  let t : P.presheaf ⟶ Q.presheaf := (PresheafOfModules.toPresheaf A).map φ
  let h := representedModuleHom M N A P Q β ρ φ
  let hModule : IsModuleObjHom R h := IsModuleObjHom.ofPointLaws R h (by
    intro X x y
    apply ρ.homEquiv'.injective
    have hφ (z : X ⟶ M) : ρ.homEquiv' (z ≫ h) = t.app (op X) (β.homEquiv' z) :=
      homEquiv_comp_representedModuleHom M N A P Q β ρ φ z
    rw [hφ, homEquiv_add, map_add, homEquiv_add, hφ, hφ]) (by
    intro X r x
    apply ρ.homEquiv'.injective
    have hφ (z : X ⟶ M) : ρ.homEquiv' (z ≫ h) = t.app (op X) (β.homEquiv' z) :=
      homEquiv_comp_representedModuleHom M N A P Q β ρ φ z
    rw [hφ, homEquiv_smul, homEquiv_smul, hφ]
    exact (φ.app (op X)).hom.map_smul _ _)
  exact { hom := h, isModuleObjHom := hModule }


/-- For a morphism `φ : P ⟶ Q` of represented module presheaves over a represented ring, the
carrier of the induced internal linear map is `representedModuleHom φ = ρ⁻¹(φ_M(β(𝟙 M)))`. -/
@[simp]
lemma homOfRepresentableBy_hom (φ : P ⟶ Q) :
    letI := RingObj.ofRepresentableBy R A α
    (homOfRepresentableBy R M N A P Q α β ρ φ).hom = representedModuleHom M N A P Q β ρ φ :=
  rfl

/-- In a braided Cartesian category over a represented ring presheaf, the internal map of an
identity morphism of a represented module presheaf is the identity on its representing module. -/
@[simp]
lemma homOfRepresentableBy_id :
    letI := RingObj.ofRepresentableBy R A α
    homOfRepresentableBy R M M A P P α β β (𝟙 P) = 𝟙 (catOfRepresentableBy R M A P α β) := by
  let := RingObj.ofRepresentableBy R A α
  apply ModuleObjCat.hom_ext
  change representedModuleHom M M A P P β β (𝟙 P) = 𝟙 M
  apply β.homEquiv'.injective
  have h := homEquiv_comp_representedModuleHom M M A P P β β (𝟙 P) (𝟙 M)
  rw [Category.id_comp] at h
  rw [h, Functor.map_id]
  rfl

/-- In a braided Cartesian category over a represented ring presheaf, the internal arrow of a
composite `φ ≫ ψ` of represented module-presheaf morphisms is the composite of the represented
internal arrows, in the same order. -/
lemma homOfRepresentableBy_comp (L : C) (S : PresheafOfModules.{wM} A)
    (ε : (S.presheaf ⋙ forget Ab).RepresentableBy L) (φ : P ⟶ Q) (ψ : Q ⟶ S) :
    letI := RingObj.ofRepresentableBy R A α
    homOfRepresentableBy R M L A P S α β ε (φ ≫ ψ) =
      homOfRepresentableBy R M N A P Q α β ρ φ ≫
        homOfRepresentableBy R N L A Q S α ρ ε ψ := by
  let := RingObj.ofRepresentableBy R A α
  apply ModuleObjCat.hom_ext
  change representedModuleHom M L A P S β ε (φ ≫ ψ) =
    representedModuleHom M N A P Q β ρ φ ≫ representedModuleHom N L A Q S ρ ε ψ
  apply ε.homEquiv'.injective
  have hleft := homEquiv_comp_representedModuleHom M L A P S β ε (φ ≫ ψ) (𝟙 M)
  have hmid := homEquiv_comp_representedModuleHom M N A P Q β ρ φ (𝟙 M)
  have hright := homEquiv_comp_representedModuleHom N L A Q S ρ ε ψ
    (representedModuleHom M N A P Q β ρ φ)
  rw [Category.id_comp] at hleft hmid
  rw [hleft, hright, hmid, Functor.map_comp]
  rfl

end CategoryTheory.ModuleObj
