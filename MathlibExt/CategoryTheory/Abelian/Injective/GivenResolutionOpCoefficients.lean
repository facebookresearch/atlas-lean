/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.GivenResolutionDerivedOp

/-!
# **Coefficient naturality of given-resolution op duality**

Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. For additive $F,G:C\to D$ and $\tau:F\to G$, the coefficient map on
ordinary right-derived functors agrees with the unop left-derived map of
$\tau^{\mathrm{op}}:G^{\mathrm{op}}\to F^{\mathrm{op}}$. The comparison is computed on any
actual injective resolution $I$ of $X$, using its canonical projective dual.

Write $r_{I,F}^n$, $o_{I,F}^n$ and $l_{I,F}^n$ for the right-derived, unop homology-op
and unop left-derived computation charts. Their composite is $d_{I,F}^n$. The map
$h_I^n(\tau)=H^n(\tau(I))$ comes from the actual coefficient transformation on the
given cocomplex. These maps require additivity, with no preservation assumption on
$F$ or $G$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory.InjectiveResolution.Selected.Dual

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
variable [HasProjectiveResolutions Cᵒᵖ]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- **Actual right-derived coefficient chart.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. Let $F,G:C\to D$ be additive and $\tau:F\to G$. For an actual resolution $I$
of $X$, write $h_I^n(\tau)=H^n(\tau(I))$.

 For an injective resolution $I$ of
$X$ and $\tau:F\to G$, the original map $(R^n\tau)_X$ satisfies
$r_{I,G}^n(R^n\tau)_X=h_I^n(\tau)r_{I,F}^n$.

Source: derived here. -/
@[reassoc]
theorem givenRightDerived_coefficient {X : C} (I : InjectiveResolution X)
    (τ : F ⟶ G) (n : ℕ) :
    (NatTrans.rightDerived τ n).app X ≫ (I.isoRightDerivedObj G n).hom =
      (I.isoRightDerivedObj F n).hom ≫
        HomologicalComplex.homologyMap
          ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) n := by
  rw [InjectiveResolution.rightDerived_app_eq τ I n]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Unop homology-op coefficient chart.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. Let $F,G:C\to D$ be additive and $\tau:F\to G$. For an actual resolution $I$
of $X$, write $h_I^n(\tau)=H^n(\tau(I))$.

 For $I$ and $\tau:F\to G$, opposing
the actual coefficient map retains $h_I^n(\tau)$ through the homology-op charts.

Source: derived here. -/
@[reassoc]
theorem givenHomologyOp_coefficient {X : C} (I : InjectiveResolution X)
    (τ : F ⟶ G) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) n ≫
        ((((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyOp n).unop).hom =
      ((((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyOp n).unop).hom ≫
        (HomologicalComplex.homologyMap
          ((τ.op.mapHomologicalComplex (ComplexShape.down ℕ)).app
            (injectiveResolutionOpProj I).complex) n).unop := by
  have h := HomologicalComplex.homologyOp_hom_naturality
    ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) n
  have h' := congrArg Quiver.Hom.unop h
  simpa only [unop_comp, Quiver.Hom.unop_op] using! h'.symm

/-- **Unop left-derived coefficient chart.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. Let $F,G:C\to D$ be additive and $\tau:F\to G$. For an actual resolution $I$
of $X$, write $h_I^n(\tau)=H^n(\tau(I))$.

 The original projective dual of $I$
computes $(L_n\tau^{\mathrm{op}})^{\mathrm{unop}}$, preserving the actual coefficient
map and the unop left-derived computation charts.

Source: derived here. -/
@[reassoc]
theorem givenLeftDerived_coefficient {X : C} (I : InjectiveResolution X)
    (τ : F ⟶ G) (n : ℕ) :
    (HomologicalComplex.homologyMap
        ((τ.op.mapHomologicalComplex (ComplexShape.down ℕ)).app
          (injectiveResolutionOpProj I).complex) n).unop ≫
        (((injectiveResolutionOpProj I).isoLeftDerivedObj G.op n).unop).hom =
      (((injectiveResolutionOpProj I).isoLeftDerivedObj F.op n).unop).hom ≫
        ((NatTrans.leftDerived τ.op n).unop).app X := by
  have h := ProjectiveResolution.leftDerived_app_eq τ.op (injectiveResolutionOpProj I) n
  have h' := congrArg Quiver.Hom.unop h
  have hr : ((NatTrans.leftDerived τ.op n).unop).app X =
      (((injectiveResolutionOpProj I).isoLeftDerivedObj F.op n).unop).inv ≫
        (HomologicalComplex.homologyMap
          ((τ.op.mapHomologicalComplex (ComplexShape.down ℕ)).app
            (injectiveResolutionOpProj I).complex) n).unop ≫
        (((injectiveResolutionOpProj I).isoLeftDerivedObj G.op n).unop).hom := by
    simpa only [unop_comp, Category.assoc] using! h'
  simp only [hr, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- **Given-resolution coefficient duality square.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. Let $F,G:C\to D$ be additive and $\tau:F\to G$. For an actual resolution $I$
of $X$, write $h_I^n(\tau)=H^n(\tau(I))$.

 For every actual injective
resolution $I$ of $X$, degree $n$ and coefficient transformation $\tau:F\to G$,
$d_{I,G}^n(R^n\tau)_X=(L_n\tau^{\mathrm{op}})^{\mathrm{unop}}_X d_{I,F}^n$.

Source: derived here. -/
@[reassoc]
theorem givenOpIso_coefficient {X : C} (I : InjectiveResolution X)
    (τ : F ⟶ G) (n : ℕ) :
    (NatTrans.rightDerived τ n).app X ≫ (givenOpIso G I n).hom =
      (givenOpIso F I n).hom ≫ ((NatTrans.leftDerived τ.op n).unop).app X := by
  let rF := I.isoRightDerivedObj F n
  let rG := I.isoRightDerivedObj G n
  let oF := (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyOp n).unop
  let oG := (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyOp n).unop
  let lF := ((injectiveResolutionOpProj I).isoLeftDerivedObj F.op n).unop
  let lG := ((injectiveResolutionOpProj I).isoLeftDerivedObj G.op n).unop
  let hτ := HomologicalComplex.homologyMap
    ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) n
  let hτop := (HomologicalComplex.homologyMap
    ((τ.op.mapHomologicalComplex (ComplexShape.down ℕ)).app
      (injectiveResolutionOpProj I).complex) n).unop
  have hr : (NatTrans.rightDerived τ n).app X ≫ rG.hom = rF.hom ≫ hτ :=
    givenRightDerived_coefficient I τ n
  have ho : hτ ≫ oG.hom = oF.hom ≫ hτop := givenHomologyOp_coefficient I τ n
  have hl : hτop ≫ lG.hom = lF.hom ≫ ((NatTrans.leftDerived τ.op n).unop).app X :=
    givenLeftDerived_coefficient I τ n
  change (NatTrans.rightDerived τ n).app X ≫ (rG.hom ≫ oG.hom ≫ lG.hom) =
    (rF.hom ≫ oF.hom ≫ lF.hom) ≫ ((NatTrans.leftDerived τ.op n).unop).app X
  calc
    _ = ((NatTrans.rightDerived τ n).app X ≫ rG.hom) ≫ oG.hom ≫ lG.hom := by
      simp only [Category.assoc]
    _ = (rF.hom ≫ hτ) ≫ oG.hom ≫ lG.hom := by rw [hr]
    _ = rF.hom ≫ (hτ ≫ oG.hom) ≫ lG.hom := by simp only [Category.assoc]
    _ = rF.hom ≫ (oF.hom ≫ hτop) ≫ lG.hom := by rw [ho]
    _ = rF.hom ≫ oF.hom ≫ (hτop ≫ lG.hom) := by simp only [Category.assoc]
    _ = rF.hom ≫ oF.hom ≫ (lF.hom ≫ ((NatTrans.leftDerived τ.op n).unop).app X) := by
      rw [hl]
    _ = _ := by simp only [Category.assoc]

/-- **Canonical coefficient duality square.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. Let $F,G:C\to D$ be additive and $\tau:F\to G$. For an actual resolution $I$
of $X$, write $h_I^n(\tau)=H^n(\tau(I))$.

 For additive $F,G:C\to D$, the
existing canonical right-derived op comparison is natural in $\tau:F\to G$.

Source: derived here. -/
@[reassoc]
theorem rightDerivedOpIsoApp_coefficient (τ : F ⟶ G) (n : ℕ) (X : C) :
    (NatTrans.rightDerived τ n).app X ≫ (G.rightDerivedOpIsoApp n X).hom =
      (F.rightDerivedOpIsoApp n X).hom ≫ ((NatTrans.leftDerived τ.op n).unop).app X := by
  simpa only [givenOpIso_eq_main] using
    givenOpIso_coefficient (injectiveResolution X) τ n

/-- **Whole canonical coefficient duality square.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. Let $F,G:C\to D$ be additive and $\tau:F\to G$. For an actual resolution $I$
of $X$, write $h_I^n(\tau)=H^n(\tau(I))$.

 The original natural
transformations $R^n\tau$ and $(L_n\tau^{\mathrm{op}})^{\mathrm{unop}}$ agree through
the existing whole right-derived op isomorphisms.

Source: derived here. -/
theorem rightDerivedOpIso_coefficient (τ : F ⟶ G) (n : ℕ) :
    NatTrans.rightDerived τ n ≫ (G.rightDerivedOpIso n).hom =
      (F.rightDerivedOpIso n).hom ≫ (NatTrans.leftDerived τ.op n).unop := by
  apply NatTrans.ext'
  funext X
  exact rightDerivedOpIsoApp_coefficient τ n X

end CategoryTheory.InjectiveResolution.Selected.Dual
