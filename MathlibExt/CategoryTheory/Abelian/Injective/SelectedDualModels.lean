/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.SelectedModels
public import MathlibExt.CategoryTheory.Abelian.Injective.OpDuality
public import Mathlib.Algebra.Homology.Opposite

/-!
# **Projective duals of selected injective model maps**

Let $C$ be abelian and $P_X$ a chosen injective resolution of each object.
The canonical opposite construction gives a projective resolution of
$X^{\mathrm{op}}$. Opposing the chosen descents reverses their source maps.
Their identity, composition and addition homotopies give an additive
functor from $C^{\mathrm{op}}$ to the homotopy category of Nat-indexed
chain complexes over $C^{\mathrm{op}}$. The degree-zero projective
augmentation retains the original source morphism.

In this file $m_P(f)$ is the original selected injective descent,
$P_X^{\mathrm{op}}$ is its canonical projective dual and $d_P(f)$ is the
opposite descent. The symbol $[u]$ denotes the homotopy class of $u$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.InjectiveResolution.Selected.Dual

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (P : ∀ X : C, InjectiveResolution X)

/-- **Canonical dual resolution.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 For $Y\in C^{\mathrm{op}}$, use the canonical
projective resolution $P_{Y^{\mathrm{unop}}}^{\mathrm{op}}$.

Source: MathlibExt.CategoryTheory.Abelian.Injective.OpDuality. -/
def resolution (Y : Cᵒᵖ) : ProjectiveResolution Y :=
  injectiveResolutionOpProj (P Y.unop)

/-- **Opposite selected descent.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 For $f:X\to Y$ in $C^{\mathrm{op}}$, the map
$d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ goes from $P_X^{\mathrm{op}}$ to
$P_Y^{\mathrm{op}}$.

Source: derived here. -/
def cochainMap {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (resolution P X).complex ⟶ (resolution P Y).complex :=
  (HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map
    (Selected.cochainMap P f.unop).op

/-- **Original term component.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 For $f:X\to Y$ and $n\in\mathbb N$, the dual
component is the opposite of $m_P(f^{\mathrm{unop}})^n$.

Source: derived here. -/
@[simp]
theorem cochainMap_f {X Y : Cᵒᵖ} (f : X ⟶ Y) (n : ℕ) :
    (cochainMap P f).f n = ((Selected.cochainMap P f.unop).f n).op := rfl

/-- **Original augmentation component.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 The degree-zero projective augmentation is
the opposite of the original injective augmentation $\iota^0$.

Source: derived here. -/
@[simp]
theorem resolution_π_zero (X : Cᵒᵖ) :
    (resolution P X).π.f 0 = ((P X.unop).ι.f 0).op := by
  change ((P X.unop).ι.f 0).op ≫ (single₀OpIso X.unop).hom.f 0 = _
  rw [single₀OpIso_hom_f_zero, Category.comp_id]

/-- **Dual augmented source square.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 For $f:X\to Y$ in the opposite category,
$\pi_Y^0 d_P(f)^0=f\pi_X^0$.

Source: derived here. -/
@[reassoc]
theorem cochainMap_zero_augmentation {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (cochainMap P f).f 0 ≫ (resolution P Y).π.f 0 =
      (resolution P X).π.f 0 ≫ f := by
  rw [cochainMap_f, resolution_π_zero, resolution_π_zero]
  have h := congrArg Quiver.Hom.op
    (Selected.cochainMap_zero_augmentation P f.unop)
  simpa only [op_comp, Quiver.Hom.op_unop] using! h

/-- **Dual identity homotopy.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 The chosen opposite descent of $1_X$ is homotopic
to the identity of the canonical projective dual complex.

Source: derived here. -/
def identityHomotopy (X : Cᵒᵖ) :
    Homotopy (cochainMap P (𝟙 X)) (𝟙 (resolution P X).complex) := by
  have h := (Selected.cochainMapIdHomotopy P X.unop).op
  simpa only [cochainMap, op_id, Functor.map_id] using! h

/-- **Dual composition homotopy.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 For $f:X\to Y$ and $g:Y\to Z$,
$d_P(gf)\simeq d_P(g)d_P(f)$, with the original opposite source order.

Source: derived here. -/
def compositionHomotopy {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Homotopy (cochainMap P (f ≫ g)) (cochainMap P f ≫ cochainMap P g) := by
  have h := (Selected.cochainMapCompHomotopy P g.unop f.unop).op
  simpa only [cochainMap, unop_comp, op_comp, Functor.map_comp] using! h

/-- **Dual addition homotopy.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 For $f,g:X\to Y$, the original opposite chosen
maps satisfy $d_P(f+g)\simeq d_P(f)+d_P(g)$.

Source: derived here. -/
def additionHomotopy {X Y : Cᵒᵖ} (f g : X ⟶ Y) :
    Homotopy (cochainMap P (f + g)) (cochainMap P f + cochainMap P g) := by
  have h := (Selected.cochainMapAddHomotopy P f.unop g.unop).op
  simpa only [cochainMap, unop_add, op_add, Functor.map_add] using! h

/-- **Dual selected model functor.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 The original opposite descents give
$\mathcal D_P:C^{\mathrm{op}}\to\operatorname{Ho}(C^{\mathrm{op}})$.

Source: derived here. -/
def models : Cᵒᵖ ⥤ HomotopyCategory Cᵒᵖ (ComplexShape.down ℕ) where
  obj X := (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).obj
    (resolution P X).complex
  map f := (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map (cochainMap P f)
  map_id X := by
    rw [← (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map_id]
    exact HomotopyCategory.eq_of_homotopy _ _ (identityHomotopy P X)
  map_comp f g := by
    rw [← (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map_comp]
    exact HomotopyCategory.eq_of_homotopy _ _ (compositionHomotopy P f g)

/-- **Dual functor map reader.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 Each $\mathcal D_P(f)$ is the homotopy class
$[d_P(f)]$ of the original opposite descent.

Source: derived here. -/
@[simp]
theorem models_map {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (models P).map f =
      (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map (cochainMap P f) := rfl

/-- **Additive dual selected models.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 The original opposite augmentation homotopies
give $\mathcal D_P(f+g)=\mathcal D_P(f)+\mathcal D_P(g)$.

Source: derived here. -/
instance : (models P).Additive where
  map_add {X Y} {f g} := by
    change (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map (cochainMap P (f + g)) =
      (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map (cochainMap P f) +
        (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map (cochainMap P g)
    rw [← (HomotopyCategory.quotient Cᵒᵖ (ComplexShape.down ℕ)).map_add]
    exact HomotopyCategory.eq_of_homotopy _ _ (additionHomotopy P f g)

/-- **Projective resolution availability.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 The actual injective family supplies
projective resolutions of all objects in $C^{\mathrm{op}}$.

Source: derived here. -/
theorem hasProjectiveResolutions : HasProjectiveResolutions Cᵒᵖ where
  out X := ⟨⟨resolution P X⟩⟩

variable [HasProjectiveResolutions Cᵒᵖ]

/-- **Canonical projective comparison.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 The actual dual augmented maps give one
natural isomorphism from the canonical projective models to $\mathcal D_P$.

Source: derived here. -/
def canonicalIso : projectiveResolutions Cᵒᵖ ≅ models P :=
  NatIso.ofComponents (fun X => (resolution P X).iso) (by
    intro X Y f
    exact ProjectiveResolution.iso_hom_naturality f (resolution P X) (resolution P Y)
      (cochainMap P f) (cochainMap_zero_augmentation P f))

/-- **Canonical comparison component.**
Let $C$ be abelian and $P_X$ actual injective resolutions. For $f:X\to Y$ in $C^{\mathrm{op}}$,
write $d_P(f)=m_P(f^{\mathrm{unop}})^{\mathrm{op}}$ for the opposite of the original selected
descent.

 At $X$, the chart is the canonical
projective-resolution chart of the actual opposite injective model.

Source: derived here. -/
@[simp]
theorem canonicalIso_app (X : Cᵒᵖ) :
    (canonicalIso P).app X = (resolution P X).iso := rfl

end CategoryTheory.InjectiveResolution.Selected.Dual
