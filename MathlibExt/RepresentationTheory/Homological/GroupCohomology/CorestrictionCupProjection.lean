/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.CoindTensorFiniteNorm
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CoinductionCupShapiro

/-!
# **The original all-degree cup/corestriction projection formula**

For finite-index \(H\le G\), original \(G\)-representations \(A,B\), and degrees \(p,q\),
the original maps satisfy \(\operatorname{cor}(\operatorname{res}(x)\cup y)=
x\cup\operatorname{cor}(y)\), with the native restriction tensor comparison on
the target coefficients. The proof uses the actual coinduction tensor projection,
its original trace compatibility, mixed cup/Shapiro naturality and the original
definition of corestriction. No projection identity is used as an input.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

@[reassoc]
private theorem moduleTensorMap_comp
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : ModuleCat.{u} k}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : Y₁ ⟶ Z₁) (i : Y₂ ⟶ Z₂) :
    (f ⊗ₘ g) ≫ (h ⊗ₘ i) = (f ≫ h) ⊗ₘ (g ≫ i) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  rfl

variable (H : Subgroup G) [H.FiniteIndex] [DecidableRel (QuotientGroup.rightRel H)]

/-- **The original all-degree cup/corestriction projection formula.**
For \(x\in H^p(G,A)\) and \(y\in H^q(H,\operatorname{Res}_H B)\), the actual maps satisfy
\(\operatorname{cor}(\operatorname{res}(x)\cup y)=x\cup\operatorname{cor}(y)\).
The given tensor restriction Iso carries the original \(H\)-tensor coefficients,
and the same finite-index trace defines both corestrictions.

Source: derived here. -/
theorem corestriction_cup_projection (A B : Rep.{u} k G) (T : H.RightTransversal) (p q : ℕ) :
    (map H.subtype (𝟙 (res H.subtype A)) p ⊗ₘ 𝟙 (groupCohomology (res H.subtype B) q)) ≫
        cup H k (res H.subtype A) (res H.subtype B) p q ≫
        map (MonoidHom.id H) (resTensorIso H.subtype A B).hom (p + q) ≫
        cor H (A ⊗ B) (p + q) =
      (𝟙 (groupCohomology A p) ⊗ₘ cor H B q) ≫ cup G k A B p q := by
  let E := coindIso (res H.subtype B) q
  let S := coindIso (res H.subtype A ⊗ res H.subtype B) (p + q)
  let R := coindIso (res H.subtype (A ⊗ B)) (p + q)
  let sigma := resTensorIso H.subtype A B
  let P := map (MonoidHom.id G) (Rep.coindTensorProjection H A (res H.subtype B)) (p + q)
  let M := map (MonoidHom.id G) (coindMap H.subtype sigma.hom) (p + q)
  let N := map (MonoidHom.id G) ((coindResAdjunction k H).counit.app (A ⊗ B)) (p + q)
  let NB := map (MonoidHom.id G) ((coindResAdjunction k H).counit.app B) q
  have hs : S.hom ≫ map (MonoidHom.id H) sigma.hom (p + q) ≫ R.inv = M := by
    rw [← Category.assoc, ← coindIso_hom_naturality]
    simp only [S, R, M, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hsn := congrArg (fun f => f ≫ N) hs
  simp only [Category.assoc] at hsn
  have hpn : P ≫ M ≫ N =
      map (MonoidHom.id G) (𝟙 A ⊗ₘ (coindResAdjunction k H).counit.app B) (p + q) := by
    dsimp only [P, M, N, sigma]
    rw [← map_id_comp, ← map_id_comp, Rep.coindTensorProjection_norm H A B T]
  have hmid : map (MonoidHom.id G) (𝟙 A) p = 𝟙 (groupCohomology A p) :=
    (functor k G p).map_id A
  apply (cancel_epi (𝟙 (groupCohomology A p) ⊗ₘ E.hom)).1
  calc
    _ = (map H.subtype (𝟙 (res H.subtype A)) p ⊗ₘ E.hom) ≫
        cup H k (res H.subtype A) (res H.subtype B) p q ≫
        map (MonoidHom.id H) sigma.hom (p + q) ≫ cor H (A ⊗ B) (p + q) := by
      rw [moduleTensorMap_comp_assoc]
      simp only [Category.id_comp, Category.comp_id, sigma]
    _ = cup G k A (coind H.subtype (res H.subtype B)) p q ≫ P ≫ S.hom ≫
        map (MonoidHom.id H) sigma.hom (p + q) ≫ cor H (A ⊗ B) (p + q) := by
      simpa only [P, S, E, Category.assoc] using
        (cup_coindTensorProjection_Shapiro_assoc H A (res H.subtype B) p q
          (map (MonoidHom.id H) sigma.hom (p + q) ≫ cor H (A ⊗ B) (p + q))).symm
    _ = cup G k A (coind H.subtype (res H.subtype B)) p q ≫ P ≫ M ≫ N := by
      simp only [cor, Category.assoc]
      rw [hsn]
    _ = cup G k A (coind H.subtype (res H.subtype B)) p q ≫
        map (MonoidHom.id G) (𝟙 A ⊗ₘ (coindResAdjunction k H).counit.app B) (p + q) := by
      rw [hpn]
    _ = (𝟙 (groupCohomology A p) ⊗ₘ NB) ≫ cup G k A B p q := by
      rw [cup_naturality, hmid]
    _ = _ := by
      simp only [cor, E, NB, Category.assoc, moduleTensorMap_comp_assoc,
        Category.id_comp, Iso.hom_inv_id_assoc]

end groupCohomology
