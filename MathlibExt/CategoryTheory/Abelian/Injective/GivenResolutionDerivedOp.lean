/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.SelectedDualCoefficients
public import MathlibExt.CategoryTheory.Abelian.Injective.ResolutionComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDuality

/-!
# **Given-resolution readers of right-derived op duality**

Let $C,D$ be abelian with injective resolutions in $C$ and projective
resolutions in $C^{\mathrm{op}}$. For an additive $F:C\to D$, the ordinary
right-derived op comparison can be read through any actual injective
resolution $I$ of $X$. Its three stages are the right-derived computation
chart, the unop homology-op chart, and the unop left-derived computation
chart of the canonical projective dual. Actual augmented source maps
retain all three stages. Identity-base descents identify the resulting
reader independently of the given resolution.

The symbols $r_I^n$, $o_I^n$ and $l_I^n$ denote these computation stages;
the resulting reader is $l_I^n o_I^n r_I^n$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory.InjectiveResolution.Selected.Dual

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
variable [HasProjectiveResolutions Cᵒᵖ]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]

/-- **Opposite actual augmented map.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F:C\to D$ be additive. The maps $r_I^n,o_I^n,l_I^n$ are the native
computation charts for an actual injective resolution $I$ of $X$.

 For $f:X\to Y$ and an augmented
$\phi:I\to J$, opposing the original map gives a projective augmented map
from $J^{\mathrm{op}}$ to $I^{\mathrm{op}}$ over $f^{\mathrm{op}}$.

Source: derived here. -/
def opAugmentedMap {X Y : C} {I : InjectiveResolution X} {J : InjectiveResolution Y}
    {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f) :
    ProjectiveResolution.Hom (injectiveResolutionOpProj J) (injectiveResolutionOpProj I) f.op where
  hom := (HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map φ.hom.op
  hom_f_zero_comp_π_f_zero := by
    change ((φ.hom.f 0).op) ≫
        (((I.ι.f 0).op) ≫ (single₀OpIso X).hom.f 0) =
      (((J.ι.f 0).op) ≫ (single₀OpIso Y).hom.f 0) ≫
        ((ChainComplex.single₀ Cᵒᵖ).map f.op).f 0
    rw [single₀OpIso_hom_f_zero, single₀OpIso_hom_f_zero, Category.comp_id,
      Category.comp_id, ChainComplex.single₀_map_f_zero]
    have h := congrArg Quiver.Hom.op φ.ι_f_zero_comp_hom_f_zero
    simpa only [CochainComplex.single₀_map_f_zero, op_comp] using! h

/-- **Given duality computation reader.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F:C\to D$ be additive. The maps $r_I^n,o_I^n,l_I^n$ are the native
computation charts for an actual injective resolution $I$ of $X$.

 For an actual injective resolution
$I$ of $X$ and $n\in\mathbb N$, the computation stages give
$R^nF(X)\cong (L_n(F^{\mathrm{op}})(X^{\mathrm{op}}))^{\mathrm{unop}}$.

Source: derived here. -/
def givenOpIso {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (F.rightDerived n).obj X ≅ (F.op.leftDerived n).unop.obj X :=
  I.isoRightDerivedObj F n ≪≫
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyOp n).unop ≪≫
    ((injectiveResolutionOpProj I).isoLeftDerivedObj F.op n).unop

/-- **Unop homology-op source square.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F:C\to D$ be additive. The maps $r_I^n,o_I^n,l_I^n$ are the native
computation charts for an actual injective resolution $I$ of $X$.

 An actual augmented cochain map
$\phi:I\to J$ retains the homology-op computation stage.

Source: derived here. -/
@[reassoc]
theorem homologyOp_unop_naturality {X Y : C} {I : InjectiveResolution X}
    {J : InjectiveResolution Y} {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n ≫
        ((((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).homologyOp n).unop).hom =
      ((((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyOp n).unop).hom ≫
        (HomologicalComplex.homologyMap
          ((F.op.mapHomologicalComplex (ComplexShape.down ℕ)).map (opAugmentedMap φ).hom) n).unop := by
  have h := HomologicalComplex.homologyOp_hom_naturality
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n
  have h' := congrArg Quiver.Hom.unop h
  simpa only [unop_comp, Quiver.Hom.unop_op] using! h'.symm

/-- **Unop left-derived source square.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F:C\to D$ be additive. The maps $r_I^n,o_I^n,l_I^n$ are the native
computation charts for an actual injective resolution $I$ of $X$.

 The opposite actual augmented map
retains the original left-derived computation chart after unop.

Source: derived here. -/
@[reassoc]
theorem leftDerived_unop_naturality {X Y : C} {I : InjectiveResolution X}
    {J : InjectiveResolution Y} {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f) (n : ℕ) :
    (HomologicalComplex.homologyMap
        ((F.op.mapHomologicalComplex (ComplexShape.down ℕ)).map (opAugmentedMap φ).hom) n).unop ≫
        (((injectiveResolutionOpProj J).isoLeftDerivedObj F.op n).unop).hom =
      (((injectiveResolutionOpProj I).isoLeftDerivedObj F.op n).unop).hom ≫
        (F.op.leftDerived n).unop.map f := by
  have h0 : (opAugmentedMap φ).hom.f 0 ≫ (injectiveResolutionOpProj I).π.f 0 =
      (injectiveResolutionOpProj J).π.f 0 ≫ f.op := by
    simpa only [ChainComplex.single₀_map_f_zero] using
      (opAugmentedMap φ).hom_f_zero_comp_π_f_zero
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality f.op
    (injectiveResolutionOpProj J) (injectiveResolutionOpProj I) (opAugmentedMap φ).hom h0 F.op n
  have h' := congrArg Quiver.Hom.unop h
  simpa only [unop_comp, Functor.comp_map] using! h'.symm

/-- **Given-resolution source naturality.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F:C\to D$ be additive. The maps $r_I^n,o_I^n,l_I^n$ are the native
computation charts for an actual injective resolution $I$ of $X$.

 For $f:X\to Y$ and an actual
augmented $\phi:I\to J$, all original computation stages retain the
source morphism through the right-derived op reader.

Source: derived here. -/
@[reassoc]
theorem givenOpIso_naturality {X Y : C} {I : InjectiveResolution X}
    {J : InjectiveResolution Y} {f : X ⟶ Y} (φ : InjectiveResolution.Hom I J f) (n : ℕ) :
    (F.rightDerived n).map f ≫ (givenOpIso F J n).hom =
      (givenOpIso F I n).hom ≫ (F.op.leftDerived n).unop.map f := by
  let rI := I.isoRightDerivedObj F n
  let rJ := J.isoRightDerivedObj F n
  let oI := (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyOp n).unop
  let oJ := (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).homologyOp n).unop
  let lI := ((injectiveResolutionOpProj I).isoLeftDerivedObj F.op n).unop
  let lJ := ((injectiveResolutionOpProj J).isoLeftDerivedObj F.op n).unop
  let hφ := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n
  let hφop := (HomologicalComplex.homologyMap
    ((F.op.mapHomologicalComplex (ComplexShape.down ℕ)).map (opAugmentedMap φ).hom) n).unop
  have hr : (F.rightDerived n).map f ≫ rJ.hom = rI.hom ≫ hφ :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ.hom
      (by simpa only [CochainComplex.single₀_map_f_zero] using φ.ι_f_zero_comp_hom_f_zero) F n
  have ho : hφ ≫ oJ.hom = oI.hom ≫ hφop := homologyOp_unop_naturality F φ n
  have hl : hφop ≫ lJ.hom = lI.hom ≫ (F.op.leftDerived n).unop.map f :=
    leftDerived_unop_naturality F φ n
  change (F.rightDerived n).map f ≫ (rJ.hom ≫ oJ.hom ≫ lJ.hom) =
    (rI.hom ≫ oI.hom ≫ lI.hom) ≫ (F.op.leftDerived n).unop.map f
  calc
    _ = ((F.rightDerived n).map f ≫ rJ.hom) ≫ oJ.hom ≫ lJ.hom := by
      simp only [Category.assoc]
    _ = (rI.hom ≫ hφ) ≫ oJ.hom ≫ lJ.hom := by rw [hr]
    _ = rI.hom ≫ (hφ ≫ oJ.hom) ≫ lJ.hom := by simp only [Category.assoc]
    _ = rI.hom ≫ (oI.hom ≫ hφop) ≫ lJ.hom := by rw [ho]
    _ = rI.hom ≫ oI.hom ≫ (hφop ≫ lJ.hom) := by simp only [Category.assoc]
    _ = rI.hom ≫ oI.hom ≫ (lI.hom ≫ (F.op.leftDerived n).unop.map f) := by
      rw [hl]
    _ = _ := by simp only [Category.assoc]

/-- **Choice-independent given-resolution reader.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F:C\to D$ be additive. The maps $r_I^n,o_I^n,l_I^n$ are the native
computation charts for an actual injective resolution $I$ of $X$.

 Two actual injective
resolutions $I,J$ of $X$ yield the same right-derived op isomorphism.

Source: derived here. -/
theorem givenOpIso_eq {X : C} (I J : InjectiveResolution X) (n : ℕ) :
    givenOpIso F I n = givenOpIso F J n := by
  apply Iso.ext
  have h := givenOpIso_naturality F (InjectiveResolution.descHom (𝟙 X) I J) n
  simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using! h.symm

/-- **Existing Main duality reader on a given model.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $F:C\to D$ be additive. The maps $r_I^n,o_I^n,l_I^n$ are the native
computation charts for an actual injective resolution $I$ of $X$.

 The given-resolution
reader equals the canonical Main right-derived op comparison.

Source: derived here. -/
theorem givenOpIso_eq_main {X : C} (I : InjectiveResolution X) (n : ℕ) :
    givenOpIso F I n = F.rightDerivedOpIsoApp n X :=
  givenOpIso_eq F I (injectiveResolution X) n

end CategoryTheory.InjectiveResolution.Selected.Dual
