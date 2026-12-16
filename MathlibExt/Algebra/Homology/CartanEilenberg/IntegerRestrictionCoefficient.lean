/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.Restriction

/-!
# Coefficient functors and restriction in the resolution direction

Restriction of a complex commutes with applying a functor that preserves
zero morphisms. Both orders have the same objects and differential maps;
the comparison has identity components. In particular, this applies to
cycles, homology and boundaries as coefficient functors on a category of
integer-indexed complexes. It makes no assertion that these functors
preserve homology of the independent resolution complex.

The final lemmas keep the original degree-zero component when a natural
number resolution is extended along `ComplexShape.embeddingUpNat.op` and
restricted again. This embedding sends `n` to `n` and retains the down
differential orientation.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uI uJ

namespace ComplexShape.Embedding

variable {I : Type uI} {J : Type uJ} {c : ComplexShape I} {c' : ComplexShape J}
  {C : Type uC} [Category.{vC} C] [HasZeroObject C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroObject D] [HasZeroMorphisms D]
  (e : c.Embedding c') [e.IsRelIff]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- **Restriction Coefficient Iso.** Let $F:\mathcal C\to\mathcal D$ preserve zero morphisms, and
let $e:c\hookrightarrow c^{\prime}$ embed complex shapes. Write $R_e$ for restriction and
apply $F$ term by term. The functors $R_eF$ and $FR_e$ are naturally isomorphic with identity
components in retained degrees.

Source: derived here. -/
def restrictionCoefficientIso :
    F.mapHomologicalComplex c' ⋙ e.restrictionFunctor D ≅
      e.restrictionFunctor C ⋙ F.mapHomologicalComplex c :=
  NatIso.ofComponents
    (fun K => HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
      (by
        intro i j hij
        change 𝟙 _ ≫ F.map (K.d (e.f i) (e.f j)) =
          F.map (K.d (e.f i) (e.f j)) ≫ 𝟙 _
        simp))
    (by
      intro K L φ
      ext i
      change F.map (φ.f (e.f i)) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (φ.f (e.f i))
      simp)

@[simp]
theorem restrictionCoefficientIso_hom_f (K : HomologicalComplex C c') (i : I) :
    ((e.restrictionCoefficientIso F).hom.app K).f i = 𝟙 _ := rfl

@[simp]
theorem restrictionCoefficientIso_inv_f (K : HomologicalComplex C c') (i : I) :
    ((e.restrictionCoefficientIso F).inv.app K).f i = 𝟙 _ := rfl

/-- **Restriction Coefficient Iso naturality.** Let $F:\mathcal C\to\mathcal D$ preserve zero
morphisms, and let $e:c\hookrightarrow c^{\prime}$ embed complex shapes. Write $R_e$ for
restriction and apply $F$ term by term. For a complex map $f:T\to T^{\prime}$, the comparison
between $R_eF$ and $FR_e$ commutes with $f$.

Source: derived here. -/
@[reassoc]
theorem restrictionCoefficientIso_naturality
    {K L : HomologicalComplex C c'} (φ : K ⟶ L) :
    (F.mapHomologicalComplex c' ⋙ e.restrictionFunctor D).map φ ≫
        (e.restrictionCoefficientIso F).hom.app L =
      (e.restrictionCoefficientIso F).hom.app K ≫
        (e.restrictionFunctor C ⋙ F.mapHomologicalComplex c).map φ :=
  (e.restrictionCoefficientIso F).hom.naturality φ

/-- **Restricted coefficient map component.** Let $F:\mathcal C\to\mathcal D$ preserve zero
morphisms,
and let $e:c\hookrightarrow c^{\prime}$ embed complex shapes. Write $R_e$ for restriction and
apply $F$ term by term. The retained-degree component after applying coefficients and
restriction is $F(f_{e(i)})$.

Source: derived here. -/
@[simp]
theorem restrictionCoefficient_map_f
    {K L : HomologicalComplex C c'} (φ : K ⟶ L) (i : I) :
    ((F.mapHomologicalComplex c' ⋙ e.restrictionFunctor D).map φ).f i =
      F.map (φ.f (e.f i)) := rfl

/-- **Coefficient restriction map component.** Let $F:\mathcal C\to\mathcal D$ preserve zero
morphisms,
and let $e:c\hookrightarrow c^{\prime}$ embed complex shapes. Write $R_e$ for restriction and
apply $F$ term by term. The retained-degree component in the reverse order is also
$F(f_{e(i)})$.

Source: derived here. -/
@[simp]
theorem coefficientRestriction_map_f
    {K L : HomologicalComplex C c'} (φ : K ⟶ L) (i : I) :
    ((e.restrictionFunctor C ⋙ F.mapHomologicalComplex c).map φ).f i =
      F.map (φ.f (e.f i)) := rfl

end ComplexShape.Embedding

namespace HomologicalComplex.IntegerResolution

variable {C : Type uC} [Category.{vC} C] [HasZeroObject C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroObject D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- **Down Int Nat Coefficient Iso.** Let $F:\mathcal C\to\mathcal D$ preserve zero morphisms, and
let $e:c\hookrightarrow c^{\prime}$ embed complex shapes. Write $R_e$ for restriction and
apply $F$ term by term. For the positive embedding $\mathbb N\hookrightarrow\mathbb Z$, the
two coefficient orders are compared by identity components.

Source: derived here. -/
def downIntNatCoefficientIso :
    F.mapHomologicalComplex (.down ℤ) ⋙
        ComplexShape.embeddingUpNat.op.restrictionFunctor D ≅
      ComplexShape.embeddingUpNat.op.restrictionFunctor C ⋙
        F.mapHomologicalComplex (.down ℕ) :=
  ComplexShape.embeddingUpNat.op.restrictionCoefficientIso F

@[simp]
theorem downIntNatCoefficientIso_hom_f_zero (K : ChainComplex C ℤ) :
    ((downIntNatCoefficientIso F).hom.app K).f 0 = 𝟙 _ := rfl

@[simp]
theorem downIntNatCoefficientIso_inv_f_zero (K : ChainComplex C ℤ) :
    ((downIntNatCoefficientIso F).inv.app K).f 0 = 𝟙 _ := rfl

/-- **Degree-zero coefficient restriction map.** Let $F:\mathcal C\to\mathcal D$ preserve zero
morphisms, and let $e:c\hookrightarrow c^{\prime}$ embed complex shapes. Write $R_e$ for
restriction and apply $F$ term by term. The component of the compared map in resolution degree
zero is $F(f_0)$.

Source: derived here. -/
@[simp]
theorem downIntNatCoefficient_map_f_zero
    {K L : ChainComplex C ℤ} (φ : K ⟶ L) :
    ((F.mapHomologicalComplex (.down ℤ) ⋙
        ComplexShape.embeddingUpNat.op.restrictionFunctor D).map φ).f 0 =
      F.map (φ.f 0) := rfl

@[simp]
theorem downIntNatCoefficient_map_f_zero'
    {K L : ChainComplex C ℤ} (φ : K ⟶ L) :
    ((ComplexShape.embeddingUpNat.op.restrictionFunctor C ⋙
        F.mapHomologicalComplex (.down ℕ)).map φ).f 0 =
      F.map (φ.f 0) := rfl

variable {F}

/-- **Degree-zero extension map.** Let $\mathcal C$ have the zero objects and morphisms used for
extension, and let $f:K\to L$ be a map of nonnegative chain complexes. Use the fixed positive
embedding $e:\mathbb N\hookrightarrow\mathbb Z$, $n\mapsto n$, and write
$\epsilon_K:(e_*K)_0\to K_0$ and $\epsilon_L:(e_*L)_0\to L_0$ for the degree-zero extension
charts. The degree-zero map of the extended and restricted complex is $\epsilon_L^{-1}\circ
f_0\circ\epsilon_K$.

Source: derived here. -/
theorem restrictExtend_map_f_zero
    {K L : ChainComplex C ℕ} (φ : K ⟶ L) :
    (HomologicalComplex.restrictionMap
        (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat.op)
        ComplexShape.embeddingUpNat.op).f 0 =
      (K.extendXIso ComplexShape.embeddingUpNat.op
        (show ComplexShape.embeddingUpNat.op.f 0 = (0 : ℤ) from rfl)).hom ≫
        φ.f 0 ≫
      (L.extendXIso ComplexShape.embeddingUpNat.op
        (show ComplexShape.embeddingUpNat.op.f 0 = (0 : ℤ) from rfl)).inv :=
  HomologicalComplex.extendMap_f φ ComplexShape.embeddingUpNat.op
    (show ComplexShape.embeddingUpNat.op.f 0 = (0 : ℤ) from rfl)

/-- **Degree-zero coefficient extension map.** Let $F:\mathcal C\to\mathcal D$ preserve zero
morphisms, and let $f:K\to L$ be a map of nonnegative chain complexes with the zero-object
hypotheses used for extension. For the fixed positive embedding $\mathbb
N\hookrightarrow\mathbb Z$, write $\epsilon_K$ and $\epsilon_L$ for the degree-zero extension
charts. The transported coefficient map is $F(\epsilon_L^{-1})\circ F(f_0)\circ
F(\epsilon_K)$; after these charts it is $F(f_0)$.

Source: derived here. -/
theorem coefficient_restrictExtend_map_f_zero
    {K L : ChainComplex C ℕ} (φ : K ⟶ L) :
    ((F.mapHomologicalComplex (.down ℕ)).map
      (HomologicalComplex.restrictionMap
        (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat.op)
        ComplexShape.embeddingUpNat.op)).f 0 =
      F.map ((K.extendXIso ComplexShape.embeddingUpNat.op
          (show ComplexShape.embeddingUpNat.op.f 0 = (0 : ℤ) from rfl)).hom) ≫
        F.map (φ.f 0) ≫
      F.map ((L.extendXIso ComplexShape.embeddingUpNat.op
          (show ComplexShape.embeddingUpNat.op.f 0 = (0 : ℤ) from rfl)).inv) := by
  change F.map ((HomologicalComplex.restrictionMap
      (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat.op)
      ComplexShape.embeddingUpNat.op).f 0) = _
  rw [restrictExtend_map_f_zero, Functor.map_comp, Functor.map_comp]

end HomologicalComplex.IntegerResolution
