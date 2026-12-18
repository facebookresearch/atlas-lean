/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.CategoryTheory.Abelian.HomExtBoundaryObstructionNaturality

/-!
# Additive coefficient functors and their actual comparison

The Hom obstruction quotient and the actual native Ext kernel are additive
coefficient functors. When `HasExt.{v} C` is chosen in the morphism universe, their
objectwise earned additive equivalences form a natural isomorphism in
`C ⥤ AddCommGrpCat.{v}`. The preceding objectwise theorem still allows independent
Hom and Ext universes; matching universes is needed here only for this common
target category.

Source: native additive quotient maps, native Ext composition, and the proved
actual obstruction equivalence. Neither original sequence splitting nor tensor
exactness is an input.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace ShortComplex

section Preadditive

variable [Preadditive C] (S : ShortComplex C)

/-- **Addition of actual quotient coefficients.**
For preadditive `C : Type u`, `Category.{v} C`, an actual short complex `S`, and
`b,c : Y ⟶ Z`, the quotient maps satisfy
\[
  \mathcal O_S(b+c)=\mathcal O_S(b)+\mathcal O_S(c).
\]
The quotient is by the native restriction image in `Hom(S.X₁,Y)`.

Source: quotient representatives, native preadditivity, and the additive quotient map. -/
lemma homExtensionObstructionMap_add {Y Z : C} (b c : Y ⟶ Z) :
    S.homExtensionObstructionMap (b + c) =
      S.homExtensionObstructionMap b + S.homExtensionObstructionMap c := by
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn' x ?_
  intro a
  change QuotientAddGroup.mk (a ≫ (b + c)) =
    QuotientAddGroup.mk (a ≫ b) + QuotientAddGroup.mk (a ≫ c)
  rw [Preadditive.comp_add]
  exact map_add (QuotientAddGroup.mk'
    ((preadditiveCoyoneda.map S.f.op).app Z).hom.range) _ _

/-- **Additive Hom obstruction coefficient functor.**
For preadditive `C : Type u`, `Category.{v} C`, and actual short complex `S`,
the functor `𝒪_S : C ⥤ AddCommGrpCat.{v}` preserves sums of coefficient maps:
\[
  \mathcal O_S(b+c)=\mathcal O_S(b)+\mathcal O_S(c).
\]
Original short exactness is not needed for this additive quotient construction.

Source: the proved addition formula for actual quotient maps. -/
instance : S.homExtensionObstructionFunctor.Additive where
  map_add b c := AddCommGrpCat.hom_ext (S.homExtensionObstructionMap_add b c)

end Preadditive

section Abelian

variable [Abelian C] [HasExt.{w} C] (S : ShortComplex C)

/-- **Addition of native Ext-kernel coefficients.**
For abelian `C : Type u`, `Category.{v} C`, `HasExt.{w} C`, actual short complex
`S`, and `b,c : Y ⟶ Z`, the actual kernel maps satisfy
\[
  \ker S.g^*(b+c)=\ker S.g^*(b)+\ker S.g^*(c).
\]
The scalar-free statement uses addition of morphisms in the original category.

Source: subtype extensionality, native `Ext.mk₀_add`, and `Ext.comp_add`. -/
lemma homExtensionKernelMap_add {Y Z : C} (b c : Y ⟶ Z) :
    S.homExtensionKernelMap (b + c) =
      S.homExtensionKernelMap b + S.homExtensionKernelMap c := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change x.val.comp (Abelian.Ext.mk₀ (b + c)) (add_zero 1) =
    x.val.comp (Abelian.Ext.mk₀ b) (add_zero 1) +
      x.val.comp (Abelian.Ext.mk₀ c) (add_zero 1)
  rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]

/-- **Additive native Ext-kernel coefficient functor.**
For abelian `C : Type u`, `Category.{v} C`, `HasExt.{w} C`, and actual short
complex `S`, the functor to `AddCommGrpCat.{w}` preserves coefficient addition:
\[
  \ker S.g^*(b+c)=\ker S.g^*(b)+\ker S.g^*(c).
\]
No generic scalar-linearity claim is made.

Source: the proved native Ext-kernel addition formula. -/
instance : S.homExtensionKernelFunctor.Additive where
  map_add b c := AddCommGrpCat.hom_ext (S.homExtensionKernelMap_add b c)

end Abelian

end ShortComplex

end CategoryTheory

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C]

namespace ShortComplex.ShortExact

variable {S : ShortComplex C} (hS : S.ShortExact)

/-- **Natural isomorphism of actual coefficient obstruction models.**
For abelian `C : Type u`, `Category.{v} C`, an Ext choice `HasExt.{v} C` in the
morphism universe, and an actual short exact `S`, the natural isomorphism is
\[
  \mathcal O_S\ \cong\
  \ker(S.g^*:\operatorname{Ext}^1(S_3,-)\to\operatorname{Ext}^1(S_2,-)).
\]
Both functors have target `AddCommGrpCat.{v}`. Its components are the actual
Hom-quotient/native-Ext-kernel equivalences, with no supplied comparison premise.

Source: native `NatIso.ofComponents` and `AddEquiv.toAddCommGrpIso`, applied to
the earned equivalence and its proved noninvertible coefficient square. -/
noncomputable def homExtensionObstructionNatIso :
    S.homExtensionObstructionFunctor ≅ S.homExtensionKernelFunctor :=
  NatIso.ofComponents
    (fun Y ↦ (hS.homExtensionObstructionEquiv Y).toAddCommGrpIso)
    (fun b ↦ AddCommGrpCat.ext fun x ↦
      (hS.homExtensionObstructionEquiv_naturality b x).symm)

/-- **Original representative of the actual natural isomorphism.**
In the same abelian `C`, morphism universe `v`, matching `HasExt.{v} C`, and
actual short exact `S` context, for `Y : C` and `a : S.X₁ ⟶ Y`,
\[
  \varepsilon_Y([a]).\mathrm{val}=\delta_S(\operatorname{mk}_0(a)).
\]
This is the native signed boundary of the original morphism `a`.

Source: the actual quotient representative and the native component conversion. -/
lemma homExtensionObstructionNatIso_hom_mk (Y : C) (a : S.X₁ ⟶ Y) :
    ((hS.homExtensionObstructionNatIso.hom.app Y) (QuotientAddGroup.mk a)).val =
      hS.homExtensionBoundary Y a :=
  hS.homExtensionObstructionEquiv_mk Y a

end ShortComplex.ShortExact

end CategoryTheory
