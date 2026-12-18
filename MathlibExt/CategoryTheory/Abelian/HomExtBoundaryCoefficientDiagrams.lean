/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.CategoryTheory.Abelian.HomExtBoundaryCoefficients

/-!
# Coefficient diagrams for nonsplit extension boundaries

For any coefficient diagram `F : J ⥤ C`, precomposition transports the actual
native signed Ext boundary to a natural transformation on `J`. Arbitrary natural
transformations of coefficient diagrams and actual morphisms of short exact
sequences give the two commuting directions. Their interchange uses the native
Ext bifunctor, so no exactness or invertibility of a coefficient functor is needed.

Source: the native Ext functors and the two signed boundary squares in
`HomExtBoundaryCoefficients`. The original short exact sequence is retained;
these transformations are Ext coefficient maps, not a spectral-sequence claim.
-/

@[expose] public section

universe w v u vJ uJ

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {J : Type uJ} [Category.{vJ} J]

namespace ShortComplex.ShortExact

variable {S : ShortComplex C} (hS : S.ShortExact)

/-- **Boundary of a given coefficient diagram.**
For abelian `C : Type u`, `Category.{v} C`, `HasExt.{w} C`, a category
`J : Type uJ` with morphism universe `vJ`, an actual short exact `S`,
`F : J ⥤ C`, and `hn : n + 1 = m`, the transformation has components
\[
  \Delta_{S,F}(j)=\delta_S:
  \operatorname{Ext}^n(S_1,Fj)\to\operatorname{Ext}^m(S_3,Fj).
\]

Source: native whiskering of `signedExtBoundaryNatTrans`; `F` is arbitrary. -/
noncomputable def signedExtBoundaryDiagram (F : J ⥤ C) (n m : ℕ)
    (hn : n + 1 = m) :
    F ⋙ Abelian.extFunctorObj S.X₁ n ⟶ F ⋙ Abelian.extFunctorObj S.X₃ m :=
  whiskerLeft F (hS.signedExtBoundaryNatTrans n m hn)

/-- **Component is the original signed boundary.**
In the same abelian `C`, `HasExt.{w}`, category `J`, actual short exact `S`,
coefficient diagram `F : J ⥤ C`, and degree equation `hn : n + 1 = m`, for
`j : J` and `a : Ext S.X₁ (F.obj j) n`,
\[
  \Delta_{S,F}(j)(a)=\delta_S(a).
\]

Source: the native component of the whiskered transformation. -/
lemma signedExtBoundaryDiagram_app (F : J ⥤ C) (n m : ℕ) (hn : n + 1 = m)
    (j : J) (a : Abelian.Ext S.X₁ (F.obj j) n) :
    (hS.signedExtBoundaryDiagram F n m hn).app j a =
      Abelian.Ext.δ hS n m hn a := rfl

/-- **Noninvertible coefficient transformation square.**
For abelian `C : Type u`, `Category.{v} C`, `HasExt.{w} C`, category `J`,
an actual short exact `S`, `F,G : J ⥤ C`, `τ : F ⟶ G`, and `hn : n + 1 = m`,
the native Ext coefficient transformations satisfy
\[
  \operatorname{Ext}(S_1,\tau)\,\Delta_{S,G}
    =\Delta_{S,F}\,\operatorname{Ext}(S_3,\tau).
\]
No inverse or preservation-of-exactness assumption is made on `τ`, `F`, or `G`.

Source: the actual naturality equation of the native signed Ext boundary. -/
lemma signedExtBoundaryDiagram_coefficient {F G : J ⥤ C} (τ : F ⟶ G)
    (n m : ℕ) (hn : n + 1 = m) :
    whiskerRight τ (Abelian.extFunctorObj S.X₁ n) ≫
        hS.signedExtBoundaryDiagram G n m hn =
      hS.signedExtBoundaryDiagram F n m hn ≫
        whiskerRight τ (Abelian.extFunctorObj S.X₃ m) := by
  apply NatTrans.ext'
  funext j
  exact (hS.signedExtBoundaryNatTrans n m hn).naturality (τ.app j)

/-- **Source square on every coefficient object.**
For abelian `C : Type u`, `Category.{v} C`, `HasExt.{w} C`, a category `J`,
actual short exact `S,T`, a morphism `φ : S ⟶ T`, `F : J ⥤ C`, and
`hn : n + 1 = m`, the transformation identity is
\[
  \varphi_1^*\,\Delta_{S,F}=\Delta_{T,F}\,\varphi_3^*.
\]
Both source maps are whiskerings of the native contravariant Ext functor.

Source: derived here componentwise from `Ext.signedBoundary_precomp`. -/
lemma signedExtBoundaryDiagram_source {T : ShortComplex C} (hT : T.ShortExact)
    (φ : S ⟶ T) (F : J ⥤ C) (n m : ℕ) (hn : n + 1 = m) :
    whiskerLeft F ((Abelian.extFunctor n).map φ.τ₁.op) ≫
        hS.signedExtBoundaryDiagram F n m hn =
      hT.signedExtBoundaryDiagram F n m hn ≫
        whiskerLeft F ((Abelian.extFunctor m).map φ.τ₃.op) := by
  apply NatTrans.ext'
  funext j
  exact AddCommGrpCat.ext fun a ↦ Abelian.Ext.signedBoundary_precomp hS hT φ hn a

/-- **Source and coefficient interchange before the boundary.**
For the same abelian and Ext universes, category `J`, actual short exact `S,T`,
`φ : S ⟶ T`, coefficient diagrams `F,G : J ⥤ C`, and `τ : F ⟶ G`, at degree
`n : ℕ` the native bifunctor square is
\[
  \varphi_1^*\,\operatorname{Ext}(S_1,\tau)
     =\operatorname{Ext}(T_1,\tau)\,\varphi_1^*.
\]
The two occurrences of `φ₁*` are evaluated at `F` and `G`, respectively.

Source: naturality of `(Abelian.extFunctor n).map φ.τ₁.op`. -/
lemma signedExtBoundaryDiagram_source_coefficient {T : ShortComplex C}
    (φ : S ⟶ T) {F G : J ⥤ C} (τ : F ⟶ G) (n : ℕ) :
    whiskerLeft F ((Abelian.extFunctor n).map φ.τ₁.op) ≫
        whiskerRight τ (Abelian.extFunctorObj S.X₁ n) =
      whiskerRight τ (Abelian.extFunctorObj T.X₁ n) ≫
        whiskerLeft G ((Abelian.extFunctor n).map φ.τ₁.op) := by
  apply NatTrans.ext'
  funext j
  exact (((Abelian.extFunctor n).map φ.τ₁.op).naturality (τ.app j)).symm

/-- **Mixed source/coefficient boundary cube.**
For abelian `C : Type u`, `Category.{v} C`, `HasExt.{w} C`, a category `J`,
actual short exact `S,T`, `φ : S ⟶ T`, `F,G : J ⥤ C`, `τ : F ⟶ G`, and
`hn : n + 1 = m`, the three-map interchange is
\[
  \varphi_1^*\,\operatorname{Ext}(S_1,\tau)\,\Delta_{S,G}
   =\Delta_{T,F}\,\operatorname{Ext}(T_3,\tau)\,\varphi_3^*.
\]
All four vertical coefficient/source maps are the native Ext functor maps.

Source: derived here by the coefficient boundary square, the actual source
boundary square, and native bifunctor naturality. -/
lemma signedExtBoundaryDiagram_interchange {T : ShortComplex C} (hT : T.ShortExact)
    (φ : S ⟶ T) {F G : J ⥤ C} (τ : F ⟶ G) (n m : ℕ) (hn : n + 1 = m) :
    whiskerLeft F ((Abelian.extFunctor n).map φ.τ₁.op) ≫
        whiskerRight τ (Abelian.extFunctorObj S.X₁ n) ≫
        hS.signedExtBoundaryDiagram G n m hn =
      hT.signedExtBoundaryDiagram F n m hn ≫
        whiskerRight τ (Abelian.extFunctorObj T.X₃ m) ≫
        whiskerLeft G ((Abelian.extFunctor m).map φ.τ₃.op) := by
  calc
    _ = whiskerLeft F ((Abelian.extFunctor n).map φ.τ₁.op) ≫
        hS.signedExtBoundaryDiagram F n m hn ≫
        whiskerRight τ (Abelian.extFunctorObj S.X₃ m) := by
      rw [hS.signedExtBoundaryDiagram_coefficient τ n m hn]
    _ = (hT.signedExtBoundaryDiagram F n m hn ≫
        whiskerLeft F ((Abelian.extFunctor m).map φ.τ₃.op)) ≫
        whiskerRight τ (Abelian.extFunctorObj S.X₃ m) := by
      rw [← Category.assoc, hS.signedExtBoundaryDiagram_source hT φ F n m hn]
    _ = hT.signedExtBoundaryDiagram F n m hn ≫
        (whiskerRight τ (Abelian.extFunctorObj T.X₃ m) ≫
          whiskerLeft G ((Abelian.extFunctor m).map φ.τ₃.op)) := by
      rw [Category.assoc]
      congr 1
      apply NatTrans.ext'
      funext j
      exact (((Abelian.extFunctor m).map φ.τ₃.op).naturality (τ.app j)).symm

end ShortComplex.ShortExact

end CategoryTheory
