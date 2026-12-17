/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.GivenResolutionOpCoefficients
public import MathlibExt.CategoryTheory.Abelian.Injective.CohomologyModels

/-!
# **Whole unop homology readers of selected dual models**

Let $C,D$ be abelian, $P_X$ a given family of injective resolutions, and $F:C\to D$
additive. The actual projective duals $P_X^{\mathrm{op}}$ give a functor
$\mathcal U_{P,F}^n:C\to D$ whose values are
$H_n(F^{\mathrm{op}}P_X^{\mathrm{op}})^{\mathrm{unop}}$. Its source maps are the
unop homology maps of the actual opposite selected descents. Opposite homotopy
identities and compositions make these maps functorial.

Write $m_P(f)$ for the original selected descent over $f:X\to Y$, and
$o_{P,F,X}^n:H^n(FP_X)\cong\mathcal U_{P,F}^n(X)$ for the unop homology-op chart.
For a coefficient transformation $\tau:F\to G$, the actual dual coefficient map
is $H_n(\tau^{\mathrm{op}}(P_X^{\mathrm{op}}))^{\mathrm{unop}}$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory.InjectiveResolution.Selected.Dual

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (P : ∀ X : C, InjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- **Unop dual homology functor.**
Let $C,D$ be abelian, $P_X$ actual injective resolutions and $F,G,H:C\to D$ additive. For
$n\in\mathbb N$, write $\mathcal
U_{P,F}^n(X)=H_n(F^{\mathrm{op}}P_X^{\mathrm{op}})^{\mathrm{unop}}$ and $o_{P,F,X}^n$ for the
native unop homology-op chart.

 For $n\in\mathbb N$, the actual opposite
selected descents give $\mathcal U_{P,F}^n(X)=
H_n(F^{\mathrm{op}}P_X^{\mathrm{op}})^{\mathrm{unop}}$ and
$\mathcal U_{P,F}^n(f)=H_n(F^{\mathrm{op}}m_P(f)^{\mathrm{op}})^{\mathrm{unop}}$.

Source: derived here. -/
def dualCohomologyModels (n : ℕ) : C ⥤ D where
  obj X := unop (((F.op.mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (resolution P (op X)).complex).homology n)
  map f := (HomologicalComplex.homologyMap
    ((F.op.mapHomologicalComplex (ComplexShape.down ℕ)).map (cochainMap P f.op)) n).unop
  map_id X := by
    have h := (F.op.mapHomotopy (identityHomotopy P (op X))).homologyMap_eq n
    have h' := congrArg Quiver.Hom.unop h
    simpa only [op_id, Functor.map_id, HomologicalComplex.homologyMap_id, unop_id] using! h'
  map_comp f g := by
    have h := (F.op.mapHomotopy (compositionHomotopy P g.op f.op)).homologyMap_eq n
    have h' := congrArg Quiver.Hom.unop h
    simpa only [op_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp,
      unop_comp] using! h'

/-- **Actual unop homology source reader.**
Let $C,D$ be abelian, $P_X$ actual injective resolutions and $F,G,H:C\to D$ additive. For
$n\in\mathbb N$, write $\mathcal
U_{P,F}^n(X)=H_n(F^{\mathrm{op}}P_X^{\mathrm{op}})^{\mathrm{unop}}$ and $o_{P,F,X}^n$ for the
native unop homology-op chart.

 The map for $f:X\to Y$ is the
unop homology of $F^{\mathrm{op}}$ applied to the opposite selected descent.

Source: derived here. -/
@[simp]
theorem dualCohomologyModels_map (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (dualCohomologyModels P F n).map f = (HomologicalComplex.homologyMap
      ((F.op.mapHomologicalComplex (ComplexShape.down ℕ)).map (cochainMap P f.op)) n).unop := rfl

/-- **Opposite homology chart at a given model.**
Let $C,D$ be abelian, $P_X$ actual injective resolutions and $F,G,H:C\to D$ additive. For
$n\in\mathbb N$, write $\mathcal
U_{P,F}^n(X)=H_n(F^{\mathrm{op}}P_X^{\mathrm{op}})^{\mathrm{unop}}$ and $o_{P,F,X}^n$ for the
native unop homology-op chart.

 The native homology-op
isomorphism gives $o_{P,F,X}^n:H^n(FP_X)\cong\mathcal U_{P,F}^n(X)$.

Source: derived here. -/
def dualCohomologyComponent (n : ℕ) (X : C) :
    (Selected.cohomologyModels P F n).obj X ≅ (dualCohomologyModels P F n).obj X :=
  (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (P X).cocomplex).homologyOp n).unop

/-- **Original source square for the unop chart.**
Let $C,D$ be abelian, $P_X$ actual injective resolutions and $F,G,H:C\to D$ additive. For
$n\in\mathbb N$, write $\mathcal
U_{P,F}^n(X)=H_n(F^{\mathrm{op}}P_X^{\mathrm{op}})^{\mathrm{unop}}$ and $o_{P,F,X}^n$ for the
native unop homology-op chart.

 For $f:X\to Y$,
$o_{P,F,Y}^n H^n(Fm_P(f))=\mathcal U_{P,F}^n(f)o_{P,F,X}^n$.

Source: derived here. -/
@[reassoc]
theorem dualCohomologyComponent_naturality (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (Selected.cohomologyModels P F n).map f ≫ (dualCohomologyComponent P F n Y).hom =
      (dualCohomologyComponent P F n X).hom ≫ (dualCohomologyModels P F n).map f := by
  have h := HomologicalComplex.homologyOp_hom_naturality
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (Selected.cochainMap P f)) n
  have h' := congrArg Quiver.Hom.unop h
  simpa only [unop_comp, Quiver.Hom.unop_op] using! h'.symm

/-- **Whole unop homology chart.**
Let $C,D$ be abelian, $P_X$ actual injective resolutions and $F,G,H:C\to D$ additive. For
$n\in\mathbb N$, write $\mathcal
U_{P,F}^n(X)=H_n(F^{\mathrm{op}}P_X^{\mathrm{op}})^{\mathrm{unop}}$ and $o_{P,F,X}^n$ for the
native unop homology-op chart.

 The actual native homology-op components
give $o_{P,F}^n:\mathcal H_{P,F}^n\cong\mathcal U_{P,F}^n$.

Source: derived here. -/
def dualCohomologyIso (n : ℕ) :
    Selected.cohomologyModels P F n ≅ dualCohomologyModels P F n :=
  NatIso.ofComponents (dualCohomologyComponent P F n) (by
    intro X Y f
    exact dualCohomologyComponent_naturality P F n f)

variable {F} {G H : C ⥤ D} [G.Additive] [H.Additive]

/-- **Actual unop coefficient map.**
Let $C,D$ be abelian, $P_X$ actual injective resolutions and $F,G,H:C\to D$ additive. For
$n\in\mathbb N$, write $\mathcal
U_{P,F}^n(X)=H_n(F^{\mathrm{op}}P_X^{\mathrm{op}})^{\mathrm{unop}}$ and $o_{P,F,X}^n$ for the
native unop homology-op chart.

 For $\tau:F\to G$, the original
coefficient transformation gives $\mathcal U_{P,F}^n\to\mathcal U_{P,G}^n$ by
unop homology of $\tau^{\mathrm{op}}$ on each actual dual resolution.

Source: derived here. -/
def dualCohomologyCoefficient (τ : F ⟶ G) (n : ℕ) :
    dualCohomologyModels P F n ⟶ dualCohomologyModels P G n where
  app X := (HomologicalComplex.homologyMap
    ((τ.op.mapHomologicalComplex (ComplexShape.down ℕ)).app
      (resolution P (op X)).complex) n).unop
  naturality X Y f := by
    have h := congrArg (fun u => HomologicalComplex.homologyMap u n)
      ((τ.op.mapHomologicalComplex (ComplexShape.down ℕ)).naturality (cochainMap P f.op))
    have h' := congrArg Quiver.Hom.unop h
    simpa only [HomologicalComplex.homologyMap_comp, unop_comp] using! h'.symm

/-- **Coefficient square of the whole unop chart.**
Let $C,D$ be abelian, $P_X$ actual injective resolutions and $F,G,H:C\to D$ additive. For
$n\in\mathbb N$, write $\mathcal
U_{P,F}^n(X)=H_n(F^{\mathrm{op}}P_X^{\mathrm{op}})^{\mathrm{unop}}$ and $o_{P,F,X}^n$ for the
native unop homology-op chart.

 For $\tau:F\to G$ and
$n\in\mathbb N$, the actual coefficient maps agree through $o_{P,F}^n$ and
$o_{P,G}^n$ on every original selected resolution.

Source: derived here. -/
theorem dualCohomologyIso_coefficient (τ : F ⟶ G) (n : ℕ) :
    Selected.cohomologyCoefficientMap P τ n ≫ (dualCohomologyIso P G n).hom =
      (dualCohomologyIso P F n).hom ≫ dualCohomologyCoefficient P τ n := by
  apply NatTrans.ext
  intro X
  have h := HomologicalComplex.homologyOp_hom_naturality
    ((τ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P X).cocomplex) n
  have h' := congrArg Quiver.Hom.unop h
  simpa only [unop_comp, Quiver.Hom.unop_op] using! h'.symm

/-- **Identity unop coefficient.**
Let $C,D$ be abelian, $P_X$ actual injective resolutions and $F,G,H:C\to D$ additive. For
$n\in\mathbb N$, write $\mathcal
U_{P,F}^n(X)=H_n(F^{\mathrm{op}}P_X^{\mathrm{op}})^{\mathrm{unop}}$ and $o_{P,F,X}^n$ for the
native unop homology-op chart.

 On every selected family,
$\mathcal U_P^n(1_F)=1_{\mathcal U_{P,F}^n}$.

Source: derived here. -/
@[simp]
theorem dualCohomologyCoefficient_id (n : ℕ) :
    dualCohomologyCoefficient P (𝟙 F) n = 𝟙 (dualCohomologyModels P F n) := by
  apply NatTrans.ext
  intro X
  change (HomologicalComplex.homologyMap
    (((𝟙 F).op.mapHomologicalComplex (ComplexShape.down ℕ)).app
      (resolution P (op X)).complex) n).unop = 𝟙 _
  simp only [NatTrans.op_id, NatTrans.mapHomologicalComplex_id, NatTrans.id_app,
    HomologicalComplex.homologyMap_id, unop_id]

/-- **Composite unop coefficients.**
Let $C,D$ be abelian, $P_X$ actual injective resolutions and $F,G,H:C\to D$ additive. For
$n\in\mathbb N$, write $\mathcal
U_{P,F}^n(X)=H_n(F^{\mathrm{op}}P_X^{\mathrm{op}})^{\mathrm{unop}}$ and $o_{P,F,X}^n$ for the
native unop homology-op chart.

 For $\tau:F\to G$ and $\sigma:G\to H$,
$\mathcal U_P^n(\sigma\tau)=\mathcal U_P^n(\sigma)\mathcal U_P^n(\tau)$.

Source: derived here. -/
theorem dualCohomologyCoefficient_comp (τ : F ⟶ G) (σ : G ⟶ H) (n : ℕ) :
    dualCohomologyCoefficient P (τ ≫ σ) n =
      dualCohomologyCoefficient P τ n ≫ dualCohomologyCoefficient P σ n := by
  apply NatTrans.ext
  intro X
  change (HomologicalComplex.homologyMap
    (((τ ≫ σ).op.mapHomologicalComplex (ComplexShape.down ℕ)).app
      (resolution P (op X)).complex) n).unop =
    (HomologicalComplex.homologyMap
      ((τ.op.mapHomologicalComplex (ComplexShape.down ℕ)).app
        (resolution P (op X)).complex) n).unop ≫
    (HomologicalComplex.homologyMap
      ((σ.op.mapHomologicalComplex (ComplexShape.down ℕ)).app
        (resolution P (op X)).complex) n).unop
  simp only [NatTrans.op_comp, NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app,
    HomologicalComplex.homologyMap_comp, unop_comp]

end CategoryTheory.InjectiveResolution.Selected.Dual
