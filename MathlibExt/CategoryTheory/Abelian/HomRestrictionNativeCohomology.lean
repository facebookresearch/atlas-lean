/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.CategoryTheory.Abelian.HomExtBoundaryFunctorComparison
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Category.Grp.Colimits

/-!
# Ordinary native cohomology of the actual Hom restriction quotient

The actual restriction `Hom(S.X₂,Y) → Hom(S.X₁,Y)` followed by zero is a native
short complex. Its ordinary homology is the categorical cokernel of restriction,
and the native AddCommGrp cokernel/quotient isomorphism identifies it with the
already-defined Hom extension obstruction quotient. The comparison is natural in
the original coefficient object. For an actual short exact `S`, composing with
the existing obstruction/kernel natural isomorphism gives the actual native Ext
restriction kernel, with the original signed boundary as characteristic reader.

Source: native short-complex homology data, native cokernel/quotient comparison,
native functor-category equivalence, and the reviewed Hom/Ext obstruction API.
No quotient or Ext connecting factory is redefined.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Opposite CategoryTheory.Limits
open scoped ZeroObject

variable {C : Type u} [Category.{v} C]

namespace ShortComplex

variable [Preadditive C] (S : ShortComplex C)

/-- **Native Hom restriction diagram.**
For preadditive `C : Type u`, `Category.{v} C`, and an actual short complex `S`,
the native short complex of coefficient functors is
\[
  \operatorname{Hom}(S_2,-)\xrightarrow{S.f^*}
    \operatorname{Hom}(S_1,-)\to0.
\]
The first map is the native preadditive coyoneda map.

Source: native `ShortComplex.mk` on the actual coefficient functors. -/
def homRestrictionDiagram : ShortComplex (C ⥤ AddCommGrpCat.{v}) :=
  ShortComplex.mk (preadditiveCoyoneda.map S.f.op)
    (0 : preadditiveCoyoneda.obj (op S.X₁) ⟶ 0) Limits.comp_zero

/-- **Given-coefficient native Hom restriction functor.**
For the same preadditive category and actual `S`, the functor to native short
complexes has values
\[
  Y\longmapsto(\operatorname{Hom}(S_2,Y)\xrightarrow{S.f^*}
    \operatorname{Hom}(S_1,Y)\to0).
\]
Its coefficient maps are evaluations of the original native functors.

Source: native `ShortComplex.FunctorEquivalence.functor` applied to the actual diagram. -/
def homRestrictionFunctor : C ⥤ ShortComplex AddCommGrpCat.{v} :=
  (ShortComplex.FunctorEquivalence.functor C AddCommGrpCat.{v}).obj S.homRestrictionDiagram

/-- **Native homology/cokernel model for the actual restriction.**
For preadditive `C : Type u`, `Category.{v} C`, actual `S`, and `Y : C`,
\[
  H(\operatorname{Hom}(S_2,Y)\to\operatorname{Hom}(S_1,Y)\to0)
    \cong\operatorname{coker}(S.f^*).
\]
This is ordinary native short-complex homology, with its actual zero second map.

Source: native `HomologyData.ofIsColimitCokernelCofork` and its homology isomorphism. -/
noncomputable def homRestrictionCokernelIso (Y : C) :
    (S.homRestrictionFunctor.obj Y).homology ≅ cokernel (S.homRestrictionFunctor.obj Y).f :=
  (ShortComplex.HomologyData.ofIsColimitCokernelCofork (S.homRestrictionFunctor.obj Y)
    (by rfl) (CokernelCofork.ofπ _ (cokernel.condition _)) (cokernelIsCokernel _)).left.homologyIso

/-- **Ordinary native homology equals the actual obstruction quotient.**
For the same preadditive `C`, actual `S`, and coefficient `Y`,
\[
  H(\operatorname{Hom}(S_2,Y)\to\operatorname{Hom}(S_1,Y)\to0)
     \cong\mathcal O_S(Y).
\]
The quotient is by the original native restriction image.

Source: native `AddCommGrpCat.cokernelIsoQuotient` and the native homology/cokernel model. -/
noncomputable def homRestrictionObstructionIso (Y : C) :
    (S.homRestrictionFunctor.obj Y).homology ≅ AddCommGrpCat.of (S.homExtensionObstruction Y) :=
  S.homRestrictionCokernelIso Y ≪≫
    AddCommGrpCat.cokernelIsoQuotient (S.homRestrictionFunctor.obj Y).f

/-- **Native cokernel/quotient characteristic projection.**
For actual `A,B : AddCommGrpCat.{v}` and `f : A ⟶ B`, the native quotient model satisfies
\[
  \pi_f\,e_f=\operatorname{mk}_{\operatorname{im}f}:B\to B/\operatorname{im}f.
\]

Source: the defining native cokernel desc and its characteristic projection equation. -/
private lemma cokernel_quotient_π {A B : AddCommGrpCat.{v}} (f : A ⟶ B) :
    cokernel.π f ≫ (AddCommGrpCat.cokernelIsoQuotient f).hom =
      AddCommGrpCat.ofHom (QuotientAddGroup.mk' f.hom.range) := by
  change cokernel.π f ≫ cokernel.desc f
    (AddCommGrpCat.ofHom (QuotientAddGroup.mk' f.hom.range)) _ = _
  exact cokernel.π_desc _ _ _

/-- **Coefficient naturality of the native homology/obstruction comparison.**
For preadditive `C : Type u`, `Category.{v} C`, actual `S`, and `b : Y ⟶ Z`,
\[
  H(\operatorname{Hom}(S,b))\,e_Z=e_Y\,\mathcal O_S(b).
\]
The Hom diagram maps and quotient maps are those of the given original coefficient.

Source: native cokernel homology-map data, the native quotient characteristic
projection, and the existing obstruction quotient coefficient map. -/
lemma homRestrictionObstructionIso_naturality {Y Z : C} (b : Y ⟶ Z) :
    ShortComplex.homologyMap (S.homRestrictionFunctor.map b) ≫
        (S.homRestrictionObstructionIso Z).hom =
      (S.homRestrictionObstructionIso Y).hom ≫ S.homExtensionObstructionFunctor.map b := by
  let A := S.homRestrictionFunctor.obj Y
  let B := S.homRestrictionFunctor.obj Z
  let φ := S.homRestrictionFunctor.map b
  have hz : A.f ≫ (φ.τ₂ ≫ cokernel.π B.f) = 0 := by
    rw [← Category.assoc, ← φ.comm₁₂, Category.assoc, cokernel.condition, Limits.comp_zero]
  let t := cokernel.desc A.f (φ.τ₂ ≫ cokernel.π B.f) hz
  have ht : cokernel.π A.f ≫ t = φ.τ₂ ≫ cokernel.π B.f := cokernel.π_desc _ _ _
  let γ := ShortComplex.HomologyMapData.ofIsColimitCokernelCofork φ
    (show A.g = 0 from rfl) (CokernelCofork.ofπ _ (cokernel.condition _))
    (cokernelIsCokernel _) (show B.g = 0 from rfl)
    (CokernelCofork.ofπ _ (cokernel.condition _)) (cokernelIsCokernel _) t ht.symm
  have hH : ShortComplex.homologyMap φ ≫ (S.homRestrictionCokernelIso Z).hom =
      (S.homRestrictionCokernelIso Y).hom ≫ t := γ.left.homologyMap_comm
  have hQ : t ≫ (AddCommGrpCat.cokernelIsoQuotient B.f).hom =
      (AddCommGrpCat.cokernelIsoQuotient A.f).hom ≫ S.homExtensionObstructionFunctor.map b := by
    apply (cancel_epi (cokernel.π A.f)).1
    calc
      _ = (cokernel.π A.f ≫ t) ≫ (AddCommGrpCat.cokernelIsoQuotient B.f).hom :=
        (Category.assoc _ _ _).symm
      _ = (φ.τ₂ ≫ cokernel.π B.f) ≫ (AddCommGrpCat.cokernelIsoQuotient B.f).hom :=
        congrArg (fun x ↦ x ≫ (AddCommGrpCat.cokernelIsoQuotient B.f).hom) ht
      _ = φ.τ₂ ≫ AddCommGrpCat.ofHom (QuotientAddGroup.mk' B.f.hom.range) := by
        rw [Category.assoc, cokernel_quotient_π]
      _ = AddCommGrpCat.ofHom (QuotientAddGroup.mk' A.f.hom.range) ≫
          S.homExtensionObstructionFunctor.map b := AddCommGrpCat.ext fun a ↦
        (S.homExtensionObstructionMap_mk b a).symm
      _ = _ := by rw [← Category.assoc, cokernel_quotient_π]
  change ShortComplex.homologyMap φ ≫
      ((S.homRestrictionCokernelIso Z).hom ≫ (AddCommGrpCat.cokernelIsoQuotient B.f).hom) =
    ((S.homRestrictionCokernelIso Y).hom ≫ (AddCommGrpCat.cokernelIsoQuotient A.f).hom) ≫ _
  calc
    _ = (ShortComplex.homologyMap φ ≫ (S.homRestrictionCokernelIso Z).hom) ≫
        (AddCommGrpCat.cokernelIsoQuotient B.f).hom := (Category.assoc _ _ _).symm
    _ = ((S.homRestrictionCokernelIso Y).hom ≫ t) ≫
        (AddCommGrpCat.cokernelIsoQuotient B.f).hom :=
      congrArg (fun x ↦ x ≫ (AddCommGrpCat.cokernelIsoQuotient B.f).hom) hH
    _ = (S.homRestrictionCokernelIso Y).hom ≫
        ((AddCommGrpCat.cokernelIsoQuotient A.f).hom ≫ S.homExtensionObstructionFunctor.map b) := by
      rw [Category.assoc, hQ]
    _ = _ := (Category.assoc _ _ _).symm

/-- **Natural ordinary homology/obstruction coefficient isomorphism.**
For preadditive `C : Type u`, `Category.{v} C`, and actual `S`, the natural
isomorphism on coefficient objects is
\[
  H\circ\operatorname{HomRestriction}(S)\cong\mathcal O_S.
\]
Its components are actual native cokernel/quotient homology comparisons.

Source: native `NatIso.ofComponents` and the proved coefficient naturality. -/
noncomputable def homRestrictionObstructionNatIso :
    S.homRestrictionFunctor ⋙ ShortComplex.homologyFunctor AddCommGrpCat.{v} ≅
      S.homExtensionObstructionFunctor :=
  NatIso.ofComponents (fun Y ↦ S.homRestrictionObstructionIso Y)
    (fun b ↦ S.homRestrictionObstructionIso_naturality b)

end ShortComplex

namespace ShortComplex.ShortExact

variable [Abelian C] [HasExt.{v} C] {S : ShortComplex C} (hS : S.ShortExact)

/-- **Actual ordinary Hom-restriction homology equals the native Ext kernel.**
For abelian `C : Type u`, `Category.{v} C`, matching `HasExt.{v} C`, and an
actual short exact original `S`, the natural isomorphism is
\[
  H(\operatorname{Hom}(S_2,-)\to\operatorname{Hom}(S_1,-)\to0)
    \cong\ker(S.g^*:\operatorname{Ext}^1(S_3,-)\to\operatorname{Ext}^1(S_2,-)).
\]
No cohomology quotient or Ext comparison is supplied as a premise.

Source: actual native homology/quotient comparison composed with the existing
reviewed Hom obstruction/native Ext-kernel natural isomorphism. -/
noncomputable def homRestrictionExtKernelNatIso :
    S.homRestrictionFunctor ⋙ ShortComplex.homologyFunctor AddCommGrpCat.{v} ≅
      S.homExtensionKernelFunctor :=
  S.homRestrictionObstructionNatIso ≪≫ hS.homExtensionObstructionNatIso

/-- **Original Hom representative of the ordinary cohomology/Ext-kernel comparison.**
For abelian `C : Type u`, `Category.{v} C`, matching `HasExt.{v} C`, actual short
exact `S`, coefficient `Y : C`, and original `a : S.X₁ ⟶ Y`, let its ordinary
native homology representative be the inverse cokernel-model image of `π(a)`.
Then the actual characteristic reader is
\[
  e_Y([a]_{\mathrm{native}}).\mathrm{val}=\delta_S(\operatorname{mk}_0(a)).
\]
The cokernel is of the original native restriction map, and the boundary has its native sign.

Source: actual native cokernel/quotient projection, inverse cancellation, and the
existing reviewed obstruction/Ext-kernel representative equation. -/
lemma homRestrictionExtKernelNatIso_representative (Y : C) (a : S.X₁ ⟶ Y) :
    ((hS.homRestrictionExtKernelNatIso.hom.app Y)
      ((S.homRestrictionCokernelIso Y).inv
        (cokernel.π (S.homRestrictionFunctor.obj Y).f a))).val =
      hS.homExtensionBoundary Y a := by
  let A := S.homRestrictionFunctor.obj Y
  let e := S.homRestrictionCokernelIso Y
  let q := AddCommGrpCat.cokernelIsoQuotient A.f
  let z := cokernel.π A.f a
  have he : e.hom (e.inv z) = z :=
    congrArg (fun f : cokernel A.f ⟶ cokernel A.f ↦ f z) e.inv_hom_id
  have hq : q.hom z = (QuotientAddGroup.mk a : S.homExtensionObstruction Y) :=
    congrArg (fun f : A.X₂ ⟶ AddCommGrpCat.of (S.homExtensionObstruction Y) ↦ f a)
      (ShortComplex.cokernel_quotient_π A.f)
  change ((hS.homExtensionObstructionNatIso.hom.app Y) (q.hom (e.hom (e.inv z)))).val = _
  rw [he, hq]
  exact hS.homExtensionObstructionNatIso_hom_mk Y a

end ShortComplex.ShortExact

end CategoryTheory
