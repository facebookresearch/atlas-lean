/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Hom extension obstructions and coefficient diagrams

Let `C : Type u` be an abelian category with morphisms in `Type v` and
`HasExt.{w} C`. For an actual short exact short complex `S`, the native signed
boundary on Ext gives a coefficient-natural obstruction to extending a map
`S.X₁ ⟶ Y` across `S.f`. No splitting of the original short exact sequence is
required. The Ext-valued natural transformations keep their native universe `w`;
the Hom-valued application may have the different universe `v`.

Source: the boundary is `CategoryTheory.Abelian.Ext.δ`, including its native
`(-1) ^ m` sign. Exactness and degree-zero comparison are the native
`Ext.δ_exact₁` and `Ext.mk₀_bijective`. The coefficient and source squares below
are derived from native Ext composition and `extClass_naturality`.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

namespace Abelian.Ext

/-- **Postcomposition of the signed Ext boundary.**
For an actual short exact `S` in the abelian category `C : Type u`, with
`Category.{v} C`, `HasExt.{w} C`, `a : Ext S.X₁ Y n`, `b : Y ⟶ Z`, and
`hn : n + 1 = m`, the native signed boundary satisfies
\[
  \delta_S(a)\circ b=\delta_S(a\circ b).
\]
The compositions with `b` are the native degree-zero Ext compositions.

Source: derived here from native `Ext.δ`, `map_zsmul`, and
`Ext.comp_assoc_of_third_deg_zero`. -/
lemma signedBoundary_postcomp {S : ShortComplex C} (hS : S.ShortExact)
    {Y Z : C} {n m : ℕ} (hn : n + 1 = m) (a : Ext S.X₁ Y n) (b : Y ⟶ Z) :
    (Ext.δ hS n m hn a).comp (Ext.mk₀ b) (add_zero m) =
      Ext.δ hS n m hn (a.comp (Ext.mk₀ b) (add_zero n)) := by
  have hc := Ext.comp_assoc_of_third_deg_zero hS.extClass a (Ext.mk₀ b)
    (show 1 + n = m by lia)
  have hz := map_zsmul ((Ext.mk₀ b).postcomp S.X₃ (add_zero m)) (Int.negOnePow m : ℤ)
    (hS.extClass.comp a (show 1 + n = m by lia))
  simpa only [Ext.δ_apply, Units.smul_def] using
    hz.trans (congrArg (fun x : Ext S.X₃ Z m ↦ (Int.negOnePow m : ℤ) • x) hc)

/-- **Source naturality of the signed Ext boundary.**
For actual short exact `S,T : ShortComplex C`, a morphism `φ : S ⟶ T`, an object
`Y : C`, `a : Ext T.X₁ Y n`, and `hn : n + 1 = m`, with the same abelian and
`HasExt.{w}` context, the boundary square is
\[
  \delta_S(\varphi_1^*a)=\varphi_3^*\delta_T(a).
\]
The source maps are precomposition by `Ext.mk₀ φ.τ₁` and `Ext.mk₀ φ.τ₃`.

Source: derived here from native `extClass_naturality`, Ext associativity, and
additivity of precomposition; the sign of native `Ext.δ` is retained. -/
lemma signedBoundary_precomp {S T : ShortComplex C} (hS : S.ShortExact)
    (hT : T.ShortExact) (φ : S ⟶ T) {Y : C} {n m : ℕ} (hn : n + 1 = m)
    (a : Ext T.X₁ Y n) :
    Ext.δ hS n m hn ((Ext.mk₀ φ.τ₁).comp a (zero_add n)) =
      (Ext.mk₀ φ.τ₃).comp (Ext.δ hT n m hn a) (zero_add m) := by
  have hc :
      hS.extClass.comp ((Ext.mk₀ φ.τ₁).comp a (zero_add n))
          (show 1 + n = m by lia) =
        (Ext.mk₀ φ.τ₃).comp
          (hT.extClass.comp a (show 1 + n = m by lia)) (zero_add m) := by
    calc
      _ = (hS.extClass.comp (Ext.mk₀ φ.τ₁) (add_zero 1)).comp a
          (show 1 + n = m by lia) :=
        (Ext.comp_assoc_of_second_deg_zero _ _ _ (show 1 + n = m by lia)).symm
      _ = ((Ext.mk₀ φ.τ₃).comp hT.extClass (zero_add 1)).comp a
          (show 1 + n = m by lia) := by
        rw [ShortComplex.ShortExact.extClass_naturality hS hT φ]
      _ = _ := Ext.comp_assoc _ _ _ (zero_add 1)
        (show 1 + n = m by lia) (show 0 + 1 + n = m by lia)
  have hz := map_zsmul ((Ext.mk₀ φ.τ₃).precomp Y (zero_add m)) (Int.negOnePow m : ℤ)
    (hT.extClass.comp a (show 1 + n = m by lia))
  simpa only [Ext.δ_apply, Units.smul_def] using
    (congrArg (fun x : Ext S.X₃ Y m ↦ (Int.negOnePow m : ℤ) • x) hc).trans hz.symm

end Abelian.Ext

namespace ShortComplex.ShortExact

variable {S : ShortComplex C} (hS : S.ShortExact)

/-- **Coefficient natural transformation of the actual Ext boundary.**
For `C : Type u` with `Category.{v} C`, `Abelian C`, `HasExt.{w} C`, an actual
short exact `S`, and `hn : n + 1 = m`, the components at `Y : C` are
\[
  \Delta_S(Y)=\delta_S:\operatorname{Ext}^n(S_1,Y)
    \longrightarrow\operatorname{Ext}^m(S_3,Y).
\]
Both functors are native `extFunctorObj` with values in `AddCommGrpCat.{w}`.

Source: derived here by packaging the native signed boundary and its proved
postcomposition square. -/
noncomputable def signedExtBoundaryNatTrans (n m : ℕ) (hn : n + 1 = m) :
    Abelian.extFunctorObj S.X₁ n ⟶ Abelian.extFunctorObj S.X₃ m where
  app Y := AddCommGrpCat.ofHom (Abelian.Ext.δ hS n m hn)
  naturality b := AddCommGrpCat.ext fun a ↦
    (Abelian.Ext.signedBoundary_postcomp hS hn a b).symm

/-- **The actual Hom extension obstruction.**
For an actual short exact `S` in the abelian category `C : Type u`, with
`Category.{v} C`, `HasExt.{w} C`, and `Y : C`, the additive map is
\[
  \partial_{S,Y}:\operatorname{Hom}(S_1,Y)\longrightarrow
     \operatorname{Ext}^1(S_3,Y),\qquad
  a\longmapsto\delta_S(\operatorname{mk}_0(a)).
\]
The Hom and Ext carriers retain their respective universes `v` and `w`.

Source: derived here by composing the native degree-zero additive equivalence
with native `Ext.δ`; no second connecting map is constructed. -/
noncomputable def homExtensionBoundary (Y : C) :
    (S.X₁ ⟶ Y) →+ Abelian.Ext S.X₃ Y 1 :=
  (Abelian.Ext.δ hS 0 1 rfl).comp Abelian.Ext.addEquiv₀.symm.toAddMonoidHom

/-- **Hom readout of the native boundary.**
In the same abelian `C`, morphism-universe `v`, Ext-universe `w`, and actual
short exact `S` context, for `Y : C` and `a : S.X₁ ⟶ Y`,
\[
  \partial_{S,Y}(a)=\delta_S(\operatorname{mk}_0(a)).
\]

Source: the defining native degree-zero Hom/Ext chart. -/
lemma homExtensionBoundary_apply {Y : C} (a : S.X₁ ⟶ Y) :
    hS.homExtensionBoundary Y a = Abelian.Ext.δ hS 0 1 rfl (Abelian.Ext.mk₀ a) := rfl

/-- **Vanishing precisely means an actual extension.**
For an actual short exact `S` in abelian `C : Type u`, with `Category.{v} C`,
`HasExt.{w} C`, `Y : C`, and `a : S.X₁ ⟶ Y`, the criterion is
\[
  \partial_{S,Y}(a)=0\quad\Longleftrightarrow\quad
  \exists b:S_2\to Y,\ S.f\,b=a.
\]
The extension is an ordinary morphism in the original category.

Source: derived here from native `Ext.δ_exact₁`, `Ext.mk₀_bijective`, and
`extClass_comp_assoc`. -/
lemma homExtensionBoundary_eq_zero_iff {Y : C} (a : S.X₁ ⟶ Y) :
    hS.homExtensionBoundary Y a = 0 ↔ ∃ b : S.X₂ ⟶ Y, S.f ≫ b = a := by
  constructor
  · intro ha
    obtain ⟨e, he⟩ := Abelian.Ext.δ_exact₁ hS (Abelian.Ext.mk₀ a) rfl ha
    obtain ⟨b, rfl⟩ := (Abelian.Ext.mk₀_bijective S.X₂ Y).2 e
    refine ⟨b, (Abelian.Ext.mk₀_bijective S.X₁ Y).1 ?_⟩
    simpa only [Abelian.Ext.mk₀_comp_mk₀] using he
  · rintro ⟨b, rfl⟩
    change Abelian.Ext.δ hS 0 1 rfl (Abelian.Ext.mk₀ (S.f ≫ b)) = 0
    simp only [Abelian.Ext.δ_apply, ← Abelian.Ext.mk₀_comp_mk₀,
      hS.extClass_comp_assoc, smul_zero]

/-- **Coefficient square for the Hom obstruction.**
For an actual short exact `S` in the same abelian and `HasExt.{w}` context,
`a : S.X₁ ⟶ Y`, and `b : Y ⟶ Z`, the square is
\[
  \partial_{S,Y}(a)\circ b=\partial_{S,Z}(a\,b).
\]
The left side is native Ext postcomposition, including the native boundary sign.

Source: derived here from `signedBoundary_postcomp` and `Ext.mk₀_comp_mk₀`. -/
lemma homExtensionBoundary_postcomp {Y Z : C} (a : S.X₁ ⟶ Y) (b : Y ⟶ Z) :
    (hS.homExtensionBoundary Y a).comp (Abelian.Ext.mk₀ b) (add_zero 1) =
      hS.homExtensionBoundary Z (a ≫ b) := by
  simpa only [homExtensionBoundary_apply, Abelian.Ext.mk₀_comp_mk₀] using
    Abelian.Ext.signedBoundary_postcomp hS rfl (Abelian.Ext.mk₀ a) b

/-- **A nonsplit sequence has its actual identity obstruction.**
For actual short exact `S` in abelian `C : Type u`, with `Category.{v} C` and
`HasExt.{w} C`, the native boundary of the identity satisfies
\[
  \partial_{S,S_1}(1)=0\quad\Longleftrightarrow\quad
  \exists r:S_2\to S_1,\ S.f\,r=1.
\]
Thus absence of an actual retraction proves this particular Ext class nonzero.

Source: derived here by the actual extension criterion with `a = 𝟙 S.X₁`. -/
lemma homExtensionBoundary_id_eq_zero_iff :
    hS.homExtensionBoundary S.X₁ (𝟙 S.X₁) = 0 ↔
      ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ :=
  hS.homExtensionBoundary_eq_zero_iff (𝟙 S.X₁)

end ShortComplex.ShortExact

end CategoryTheory
