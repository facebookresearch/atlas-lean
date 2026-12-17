/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequenceTwoOutOfThree

/-!
# Original long-exact-sequence map identities and composition

A map of original short exact sequences gives the actual homology arrows on
all three terms, with the native naturality square at the connecting morphism.
These arrows retain identities and composition before any isomorphism is chosen.
When a missing term is a quasi-isomorphism by the four lemma, its inverse readers
are consequences of the original map squares and the earned homology isomorphism.
Composition in these formulas uses diagram order \(a\,;\,b\): first \(a\), then \(b\).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.HomologySequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type w} {c : ComplexShape I}
    {S T U : ShortComplex (HomologicalComplex C c)}
    (φ : S ⟶ T) (ψ : T ⟶ U)
    (hS : S.ShortExact) (hT : T.ShortExact) (hU : U.ShortExact)

/-- **Original first homology arrow respects composition.**

For actual sequence maps \(φ,ψ\),
\(H_i((φ\,;\,ψ)_1)=H_i(φ_1)\,;\,H_i(ψ_1)\).

Source: derived here.
-/
theorem homology_first_comp (i : I) :
    homologyMap (φ ≫ ψ).τ₁ i = homologyMap φ.τ₁ i ≫ homologyMap ψ.τ₁ i := by
  change homologyMap (φ.τ₁ ≫ ψ.τ₁) i = _
  exact homologyMap_comp _ _ _

/-- **Original middle homology arrow respects composition.**

For actual sequence maps \(φ,ψ\),
\(H_i((φ\,;\,ψ)_2)=H_i(φ_2)\,;\,H_i(ψ_2)\).

Source: derived here.
-/
theorem homology_middle_comp (i : I) :
    homologyMap (φ ≫ ψ).τ₂ i = homologyMap φ.τ₂ i ≫ homologyMap ψ.τ₂ i := by
  change homologyMap (φ.τ₂ ≫ ψ.τ₂) i = _
  exact homologyMap_comp _ _ _

/-- **Original last homology arrow respects composition.**

For actual sequence maps \(φ,ψ\),
\(H_i((φ\,;\,ψ)_3)=H_i(φ_3)\,;\,H_i(ψ_3)\).

Source: derived here.
-/
theorem homology_last_comp (i : I) :
    homologyMap (φ ≫ ψ).τ₃ i = homologyMap φ.τ₃ i ≫ homologyMap ψ.τ₃ i := by
  change homologyMap (φ.τ₃ ≫ ψ.τ₃) i = _
  exact homologyMap_comp _ _ _

/-- **Original connecting square of a composite map.**

For \(c(i,j)\), the original maps satisfy
\(\delta_S\,;\,H_j(φ_1)\,;\,H_j(ψ_1)
 =H_i(φ_3)\,;\,H_i(ψ_3)\,;\,\delta_U\).

Source: derived here.
-/
theorem connecting_comp (i j : I) (hij : c.Rel i j) :
    hS.δ i j hij ≫ homologyMap φ.τ₁ j ≫ homologyMap ψ.τ₁ j =
      homologyMap φ.τ₃ i ≫ homologyMap ψ.τ₃ i ≫ hU.δ i j hij := by
  calc
    _ = homologyMap φ.τ₃ i ≫ hT.δ i j hij ≫ homologyMap ψ.τ₁ j := by
      rw [← Category.assoc, δ_naturality φ hS hT i j hij, Category.assoc]
    _ = _ := by rw [δ_naturality ψ hT hU i j hij]

/-- **Original first homology isomorphism earned by the other two maps.**

If \(φ_2,φ_3\) are quasi-isomorphisms, the actual first homology map
\(H_i(φ_1)\) defines \(H_i(S_1)\simeq H_i(T_1)\).

Source: derived here.
-/
def firstHomologyIso_of_middle_last (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) (i : I) :
    S.X₁.homology i ≅ T.X₁.homology i := by
  letI := quasiIso_first φ hS hT h₂ h₃
  exact asIso (homologyMap φ.τ₁ i)

/-- **Original first homology isomorphism has the actual given map as hom.**

The earned first-term isomorphism reads \(e_1.hom=H_i(φ_1)\).

Source: derived here.
-/
theorem firstHomologyIso_of_middle_last_hom
    (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) (i : I) :
    (firstHomologyIso_of_middle_last φ hS hT h₂ h₃ i).hom = homologyMap φ.τ₁ i := rfl

/-- **Original middle homology isomorphism earned by the outer maps.**

If \(φ_1,φ_3\) are quasi-isomorphisms, the actual middle homology map
\(H_i(φ_2)\) defines \(H_i(S_2)\simeq H_i(T_2)\).

Source: derived here.
-/
def middleHomologyIso_of_outer (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) (i : I) :
    S.X₂.homology i ≅ T.X₂.homology i := by
  letI := quasiIso_middle φ hS hT h₁ h₃
  exact asIso (homologyMap φ.τ₂ i)

/-- **Original middle homology isomorphism has the actual given map as hom.**

The earned middle-term isomorphism reads \(e_2.hom=H_i(φ_2)\).

Source: derived here.
-/
theorem middleHomologyIso_of_outer_hom
    (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) (i : I) :
    (middleHomologyIso_of_outer φ hS hT h₁ h₃ i).hom = homologyMap φ.τ₂ i := rfl

/-- **Inverse reader of the original first inclusion square.**

If the original maps \(φ_1,φ_2\) are quasi-isomorphisms, then
\(H_i(φ_1)^{-1}\,;\,H_i(S.f)=H_i(T.f)\,;\,H_i(φ_2)^{-1}\).

Source: derived here.
-/
theorem first_inclusion_inv (h₁ : QuasiIso φ.τ₁) (h₂ : QuasiIso φ.τ₂) (i : I) :
    inv (homologyMap φ.τ₁ i) ≫ homologyMap S.f i =
      homologyMap T.f i ≫ inv (homologyMap φ.τ₂ i) := by
  letI := h₁
  letI := h₂
  apply (cancel_mono (homologyMap φ.τ₂ i)).1
  conv_rhs => rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h : homologyMap S.f i ≫ homologyMap φ.τ₂ i =
      homologyMap φ.τ₁ i ≫ homologyMap T.f i := by
    simp only [← homologyMap_comp, φ.comm₁₂]
  rw [Category.assoc, h, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- **Inverse reader of the original last projection square.**

For quasi-isomorphisms \(φ_2,φ_3\),
\(H_i(φ_2)^{-1}\,;\,H_i(S.g)=H_i(T.g)\,;\,H_i(φ_3)^{-1}\).

Source: derived here.
-/
theorem last_projection_inv (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) (i : I) :
    inv (homologyMap φ.τ₂ i) ≫ homologyMap S.g i =
      homologyMap T.g i ≫ inv (homologyMap φ.τ₃ i) := by
  letI := h₂
  letI := h₃
  apply (cancel_mono (homologyMap φ.τ₃ i)).1
  conv_rhs => rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h : homologyMap S.g i ≫ homologyMap φ.τ₃ i =
      homologyMap φ.τ₂ i ≫ homologyMap T.g i := by
    simp only [← homologyMap_comp, φ.comm₂₃]
  rw [Category.assoc, h, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- **Inverse reader of the original connecting square.**

For \(c(i,j)\) and quasi-isomorphisms \(φ_1,φ_3\),
\(H_i(φ_3)^{-1}\,;\,\delta_S=\delta_T\,;\,H_j(φ_1)^{-1}\).

Source: derived here.
-/
theorem connecting_inv (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃)
    (i j : I) (hij : c.Rel i j) :
    inv (homologyMap φ.τ₃ i) ≫ hS.δ i j hij =
      hT.δ i j hij ≫ inv (homologyMap φ.τ₁ j) := by
  letI := h₁
  letI := h₃
  apply (cancel_mono (homologyMap φ.τ₁ j)).1
  conv_rhs => rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [Category.assoc, δ_naturality φ hS hT i j hij, ← Category.assoc,
    IsIso.inv_hom_id, Category.id_comp]

end HomologicalComplex.HomologySequence
