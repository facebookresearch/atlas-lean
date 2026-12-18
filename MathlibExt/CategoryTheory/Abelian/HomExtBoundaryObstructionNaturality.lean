/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.CategoryTheory.Abelian.HomExtBoundaryObstruction

/-!
# Coefficient maps on the actual obstruction quotient

The ordinary Hom restriction quotient is functorial in the coefficient object.
The kernel of the next native Ext restriction has its native postcomposition
maps. For an actual short exact sequence, the earned quotient/kernel equivalence
commutes with these maps, including noninvertible coefficient morphisms.

Source: native quotient maps and native Ext composition. Naturality of the
actual equivalence follows on quotient representatives from the signed Hom
boundary square; no coefficient equivalence or preservation premise is supplied.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace ShortComplex

section Preadditive

variable [Preadditive C] (S : ShortComplex C)

/-- **Coefficient map on the actual Hom quotient.**
For preadditive `C : Type u`, `Category.{v} C`, an actual short complex `S`, and
`b : Y ⟶ Z`, the quotient homomorphism is
\[
  \mathcal O_S(b):\mathcal O_S(Y)\to\mathcal O_S(Z),\qquad
  [a]\longmapsto[a\,b].
\]
Associativity sends an actual restriction from `S.X₂` to an actual restriction.

Source: native `QuotientAddGroup.map` of the preadditive coyoneda coefficient map. -/
def homExtensionObstructionMap {Y Z : C} (b : Y ⟶ Z) :
    S.homExtensionObstruction Y →+ S.homExtensionObstruction Z :=
  QuotientAddGroup.map _ _ ((preadditiveCoyoneda.obj (op S.X₁)).map b).hom (by
    rintro a ⟨r, rfl⟩
    exact ⟨r ≫ b, (Category.assoc S.f r b).symm⟩)

/-- **Representative of the coefficient quotient map.**
For the same preadditive category, actual short complex `S`, `b : Y ⟶ Z`, and
`a : S.X₁ ⟶ Y`, the actual representative equation is
\[
  \mathcal O_S(b)([a])=[a\,b].
\]

Source: native `QuotientAddGroup.map_mk`. -/
lemma homExtensionObstructionMap_mk {Y Z : C} (b : Y ⟶ Z) (a : S.X₁ ⟶ Y) :
    S.homExtensionObstructionMap b (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (a ≫ b) := rfl

/-- **Identity coefficient on the quotient.**
For preadditive `C : Type u`, `Category.{v} C`, actual short complex `S`, and
`Y : C`,
\[
  \mathcal O_S(1_Y)=1_{\mathcal O_S(Y)}.
\]
The identity is equality of the actual additive quotient homomorphisms.

Source: quotient induction and the native category identity law. -/
lemma homExtensionObstructionMap_id (Y : C) :
    S.homExtensionObstructionMap (𝟙 Y) = AddMonoidHom.id (S.homExtensionObstruction Y) := by
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn' x ?_
  intro a
  simp only [homExtensionObstructionMap_mk, AddMonoidHom.id_apply, Category.comp_id]

/-- **Composition of actual coefficient quotient maps.**
For preadditive `C : Type u`, `Category.{v} C`, actual short complex `S`,
`b : Y ⟶ Z`, and `c : Z ⟶ T`,
\[
  \mathcal O_S(bc)=\mathcal O_S(c)\circ\mathcal O_S(b).
\]
Neither coefficient morphism is assumed invertible or monic.

Source: quotient representatives and native associativity. -/
lemma homExtensionObstructionMap_comp {Y Z T : C} (b : Y ⟶ Z) (c : Z ⟶ T) :
    S.homExtensionObstructionMap (b ≫ c) =
      (S.homExtensionObstructionMap c).comp (S.homExtensionObstructionMap b) := by
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn' x ?_
  intro a
  simp only [homExtensionObstructionMap_mk, AddMonoidHom.comp_apply, Category.assoc]

/-- **The actual Hom obstruction coefficient functor.**
For preadditive `C : Type u`, `Category.{v} C`, and an actual short complex `S`,
the functor to `AddCommGrpCat.{v}` is
\[
  Y\longmapsto\mathcal O_S(Y),\qquad b\longmapsto\mathcal O_S(b).
\]
No exactness hypothesis on `S` is needed to define this quotient functor.

Source: the native quotient maps with their proved identity and composition laws. -/
def homExtensionObstructionFunctor : C ⥤ AddCommGrpCat.{v} where
  obj Y := AddCommGrpCat.of (S.homExtensionObstruction Y)
  map b := AddCommGrpCat.ofHom (S.homExtensionObstructionMap b)
  map_id Y := AddCommGrpCat.hom_ext (S.homExtensionObstructionMap_id Y)
  map_comp b c := AddCommGrpCat.hom_ext (S.homExtensionObstructionMap_comp b c)

end Preadditive

section Abelian

variable [Abelian C] [HasExt.{w} C] (S : ShortComplex C)

/-- **Coefficient map on the actual Ext restriction kernel.**
For abelian `C : Type u`, `Category.{v} C`, `HasExt.{w} C`, actual short complex
`S`, and `b : Y ⟶ Z`, the kernel map is
\[
  \ker S.g^*_Y\to\ker S.g^*_Z,\qquad x\longmapsto x\circ b.
\]
Both kernels are of native precomposition by `Ext.mk₀ S.g` in degree one.

Source: native Ext postcomposition and associativity with the actual restriction. -/
noncomputable def homExtensionKernelMap {Y Z : C} (b : Y ⟶ Z) :
    ((Abelian.Ext.mk₀ S.g).precomp Y (zero_add 1)).ker →+
      ((Abelian.Ext.mk₀ S.g).precomp Z (zero_add 1)).ker where
  toFun x := ⟨x.val.comp (Abelian.Ext.mk₀ b) (add_zero 1), by
    change (Abelian.Ext.mk₀ S.g).comp
      (x.val.comp (Abelian.Ext.mk₀ b) (add_zero 1)) (zero_add 1) = 0
    rw [← Abelian.Ext.comp_assoc_of_third_deg_zero, x.property, Abelian.Ext.zero_comp]⟩
  map_zero' := Subtype.ext (Abelian.Ext.zero_comp _ _ _)
  map_add' x y := Subtype.ext (Abelian.Ext.add_comp _ _ _ _)

/-- **Native Ext value of the kernel coefficient map.**
For the same abelian and `HasExt.{w}` context, actual short complex `S`,
`b : Y ⟶ Z`, and `x : ker S.g^*_Y`,
\[
  (\ker S.g^*(b)(x)).\mathrm{val}=x.\mathrm{val}\circ b.
\]

Source: the actual subtype corestriction of native Ext postcomposition. -/
lemma homExtensionKernelMap_val {Y Z : C} (b : Y ⟶ Z)
    (x : ((Abelian.Ext.mk₀ S.g).precomp Y (zero_add 1)).ker) :
    (S.homExtensionKernelMap b x).val = x.val.comp (Abelian.Ext.mk₀ b) (add_zero 1) := rfl

/-- **Identity coefficient on the native Ext kernel.**
For abelian `C : Type u`, `Category.{v} C`, `HasExt.{w} C`, actual short complex
`S`, and `Y : C`,
\[
  \ker S.g^*(1_Y)=1_{\ker S.g^*_Y}.
\]

Source: subtype extensionality and native `Ext.comp_mk₀_id`. -/
lemma homExtensionKernelMap_id (Y : C) :
    S.homExtensionKernelMap (𝟙 Y) =
      AddMonoidHom.id (((Abelian.Ext.mk₀ S.g).precomp Y (zero_add 1)).ker) := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact Abelian.Ext.comp_mk₀_id x.val

/-- **Composition on the actual Ext kernel.**
For abelian `C : Type u`, `Category.{v} C`, `HasExt.{w} C`, actual short complex
`S`, and coefficient morphisms `b : Y ⟶ Z`, `c : Z ⟶ T`,
\[
  \ker S.g^*(bc)=\ker S.g^*(c)\circ\ker S.g^*(b).
\]
The order is actual postcomposition on Ext, not a scalar commutativity claim.

Source: native `Ext.mk₀_comp_mk₀` and Ext associativity. -/
lemma homExtensionKernelMap_comp {Y Z T : C} (b : Y ⟶ Z) (c : Z ⟶ T) :
    S.homExtensionKernelMap (b ≫ c) =
      (S.homExtensionKernelMap c).comp (S.homExtensionKernelMap b) := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change x.val.comp (Abelian.Ext.mk₀ (b ≫ c)) (add_zero 1) =
    (x.val.comp (Abelian.Ext.mk₀ b) (add_zero 1)).comp
      (Abelian.Ext.mk₀ c) (add_zero 1)
  rw [← Abelian.Ext.mk₀_comp_mk₀]
  exact (Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ (add_zero 1)).symm

/-- **The native Ext-kernel coefficient functor.**
For abelian `C : Type u`, `Category.{v} C`, `HasExt.{w} C`, and actual short
complex `S`, the functor to `AddCommGrpCat.{w}` is
\[
  Y\longmapsto\ker(S.g^*:\operatorname{Ext}^1(S_3,Y)
    \to\operatorname{Ext}^1(S_2,Y)).
\]
Its maps are native Ext postcomposition restricted to the actual kernels.

Source: the proved native-kernel coefficient maps and their functor laws. -/
noncomputable def homExtensionKernelFunctor : C ⥤ AddCommGrpCat.{w} where
  obj Y := AddCommGrpCat.of (((Abelian.Ext.mk₀ S.g).precomp Y (zero_add 1)).ker)
  map b := AddCommGrpCat.ofHom (S.homExtensionKernelMap b)
  map_id Y := AddCommGrpCat.hom_ext (S.homExtensionKernelMap_id Y)
  map_comp b c := AddCommGrpCat.hom_ext (S.homExtensionKernelMap_comp b c)

end Abelian

end ShortComplex

namespace ShortComplex.ShortExact

variable [Abelian C] [HasExt.{w} C] {S : ShortComplex C} (hS : S.ShortExact)

/-- **Naturality of the earned Hom-quotient/Ext-kernel equivalence.**
For actual short exact `S` in abelian `C : Type u`, `Category.{v} C`,
`HasExt.{w} C`, `b : Y ⟶ Z`, and `x : 𝒪_S(Y)`, the actual square is
\[
  \ker S.g^*(b)(\varepsilon_Y(x))
    =\varepsilon_Z(\mathcal O_S(b)(x)).
\]
The two objectwise additive equivalences may have carriers in different universes.

Source: quotient induction, the characteristic representative equation, and
the actual signed Hom boundary coefficient square. -/
lemma homExtensionObstructionEquiv_naturality {Y Z : C} (b : Y ⟶ Z)
    (x : S.homExtensionObstruction Y) :
    S.homExtensionKernelMap b (hS.homExtensionObstructionEquiv Y x) =
      hS.homExtensionObstructionEquiv Z (S.homExtensionObstructionMap b x) := by
  refine Quotient.inductionOn' x ?_
  intro a
  apply Subtype.ext
  rw [ShortComplex.homExtensionKernelMap_val, homExtensionObstructionEquiv_mk,
    ShortComplex.homExtensionObstructionMap_mk, homExtensionObstructionEquiv_mk]
  exact hS.homExtensionBoundary_postcomp a b

end ShortComplex.ShortExact

end CategoryTheory
