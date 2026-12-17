/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.SelectedDualCohomology
public import MathlibExt.CategoryTheory.Abelian.Injective.NativeRightDerivedModels

/-!
# **Selected-family charts for ordinary op duality**

Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions
in $C^{\mathrm{op}}$, and let $P,Q$ be actual injective resolution families. For
additive $F:C\to D$, the unop left-derived functor is computed by the actual dual
family. The resulting chart has values
$l_{P,F,X}^n:\mathcal U_{P,F}^n(X)\cong(L_nF^{\mathrm{op}})^{\mathrm{unop}}(X)$.

The original right-derived chart is $r_{P,F}^n:R^nF\cong\mathcal H_{P,F}^n$, and
$o_{P,F}^n$ is the unop homology-op chart. Their three-stage composite is the
existing ordinary right-derived op comparison. The family comparison below
comes from the already-earned comparison of actual injective models, conjugated
by the two homology-op charts.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory.InjectiveResolution.Selected.Dual

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
variable [HasProjectiveResolutions Cᵒᵖ]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (P Q : ∀ X : C, InjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- **Whole dual left-derived chart.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $P,Q$ be actual injective families. For additive $F:C\to D$, write
$r_{P,F}^n,o_{P,F}^n,l_{P,F}^n$ for the three native computation charts.

 The actual dual resolution $P_X^{\mathrm{op}}$
computes $l_{P,F,X}^n:\mathcal U_{P,F}^n(X)\cong
(L_nF^{\mathrm{op}})^{\mathrm{unop}}(X)$, naturally in the original source $X$.

Source: derived here. -/
def dualLeftDerivedIso (n : ℕ) :
    dualCohomologyModels P F n ≅ (F.op.leftDerived n).unop :=
  NatIso.ofComponents (fun X => ((resolution P (op X)).isoLeftDerivedObj F.op n).unop) (by
    intro X Y f
    exact leftDerived_unop_naturality F (Selected.augmentedMap P f) n)

/-- **Original left-derived chart component.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $P,Q$ be actual injective families. For additive $F:C\to D$, write
$r_{P,F}^n,o_{P,F}^n,l_{P,F}^n$ for the three native computation charts.

 Every component retains the
native computation isomorphism of the actual projective dual resolution.

Source: derived here. -/
@[simp]
theorem dualLeftDerivedIso_app (n : ℕ) (X : C) :
    (dualLeftDerivedIso P F n).app X =
      ((resolution P (op X)).isoLeftDerivedObj F.op n).unop := rfl

/-- **Three actual charts recover canonical duality.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $P,Q$ be actual injective families. For additive $F:C\to D$, write
$r_{P,F}^n,o_{P,F}^n,l_{P,F}^n$ for the three native computation charts.

 For every selected family
$P$, the composite $l_{P,F}^n o_{P,F}^n r_{P,F}^n$ equals the existing ordinary
right-derived op isomorphism. No comparison outcome is supplied as a premise.

Source: derived here. -/
theorem threeCharts_eq_rightDerivedOpIso (n : ℕ) :
    Selected.nativeDerivedIso P F n ≪≫ dualCohomologyIso P F n ≪≫
        dualLeftDerivedIso P F n = F.rightDerivedOpIso n := by
  apply Iso.ext
  apply NatTrans.ext
  intro X
  change (givenOpIso F (P X) n).hom = (F.rightDerivedOpIsoApp n X).hom
  exact congrArg Iso.hom (givenOpIso_eq_main F (P X) n)

/-- **Selected-family independence of duality.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $P,Q$ be actual injective families. For additive $F:C\to D$, write
$r_{P,F}^n,o_{P,F}^n,l_{P,F}^n$ for the three native computation charts.

 Two actual resolution families
$P,Q$ yield the same three-chart right-derived op comparison.

Source: derived here. -/
theorem threeCharts_choice_independent (n : ℕ) :
    Selected.nativeDerivedIso P F n ≪≫ dualCohomologyIso P F n ≪≫ dualLeftDerivedIso P F n =
      Selected.nativeDerivedIso Q F n ≪≫ dualCohomologyIso Q F n ≪≫ dualLeftDerivedIso Q F n := by
  rw [threeCharts_eq_rightDerivedOpIso, threeCharts_eq_rightDerivedOpIso]

/-- **Actual dual homology family comparison.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $P,Q$ be actual injective families. For additive $F:C\to D$, write
$r_{P,F}^n,o_{P,F}^n,l_{P,F}^n$ for the three native computation charts.

 For the two given families,
$u_{P,Q,F}^n:\mathcal U_{P,F}^n\cong\mathcal U_{Q,F}^n$ is the original injective
homology comparison transported through the two unop homology-op charts.

Source: derived here. -/
def dualCohomologyComparison (n : ℕ) :
    dualCohomologyModels P F n ≅ dualCohomologyModels Q F n :=
  (dualCohomologyIso P F n).symm ≪≫ Selected.cohomologyComparison P Q F n ≪≫
    dualCohomologyIso Q F n

/-- **Original dual comparison homology reader.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $P,Q$ be actual injective families. For additive $F:C\to D$, write
$r_{P,F}^n,o_{P,F}^n,l_{P,F}^n$ for the three native computation charts.

 The map $u_{P,Q,F,X}^n$ is
the unop homology of the actual opposite identity-base descent from $Q_X$ to
$P_X$, retaining its original source and target.

Source: derived here. -/
theorem dualCohomologyComparison_hom_app (n : ℕ) (X : C) :
    (dualCohomologyComparison P Q F n).hom.app X =
      (HomologicalComplex.homologyMap
        ((HomologicalComplex.opFunctor D (ComplexShape.up ℕ)).map
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (InjectiveResolution.desc (𝟙 X) (Q X) (P X))).op) n).unop := by
  let oP := (dualCohomologyComponent P F n X)
  let oQ := (dualCohomologyComponent Q F n X)
  let h := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (InjectiveResolution.desc (𝟙 X) (Q X) (P X))) n
  let hop := (HomologicalComplex.homologyMap
    ((HomologicalComplex.opFunctor D (ComplexShape.up ℕ)).map
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (𝟙 X) (Q X) (P X))).op) n).unop
  have h0 := HomologicalComplex.homologyOp_hom_naturality
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (InjectiveResolution.desc (𝟙 X) (Q X) (P X))) n
  have he : h ≫ oQ.hom = oP.hom ≫ hop := by
    simpa only [unop_comp, Quiver.Hom.unop_op] using! (congrArg Quiver.Hom.unop h0).symm
  change oP.inv ≫ h ≫ oQ.hom = hop
  rw [he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **Family comparison retains the actual left-derived reader.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $P,Q$ be actual injective families. For additive $F:C\to D$, write
$r_{P,F}^n,o_{P,F}^n,l_{P,F}^n$ for the three native computation charts.

 For $P,Q$,
$l_{Q,F}^n u_{P,Q,F}^n=l_{P,F}^n$.

Source: derived here. -/
theorem dualLeftDerivedIso_comparison (n : ℕ) :
    (dualCohomologyComparison P Q F n).hom ≫ (dualLeftDerivedIso Q F n).hom =
      (dualLeftDerivedIso P F n).hom := by
  apply NatTrans.ext
  intro X
  let φ := InjectiveResolution.descHom (𝟙 X) (P X) (Q X)
  have h := leftDerived_unop_naturality F φ n
  rw [Functor.map_id, Category.comp_id] at h
  rw [NatTrans.comp_app, dualCohomologyComparison_hom_app]
  exact h

variable {F} {G : C ⥤ D} [G.Additive]

/-- **Coefficient naturality of the actual left-derived chart.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $P,Q$ be actual injective families. For additive $F:C\to D$, write
$r_{P,F}^n,o_{P,F}^n,l_{P,F}^n$ for the three native computation charts.

 For
$\tau:F\to G$, the original coefficient maps satisfy
$l_{P,G}^n\mathcal U_P^n(\tau)=(L_n\tau^{\mathrm{op}})^{\mathrm{unop}}l_{P,F}^n$.

Source: derived here. -/
theorem dualLeftDerivedIso_coefficient (τ : F ⟶ G) (n : ℕ) :
    dualCohomologyCoefficient P τ n ≫ (dualLeftDerivedIso P G n).hom =
      (dualLeftDerivedIso P F n).hom ≫ (NatTrans.leftDerived τ.op n).unop := by
  apply NatTrans.ext
  intro X
  exact givenLeftDerived_coefficient (P X) τ n

/-- **Simultaneous family and coefficient square.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$, and let $P,Q$ be actual injective families. For additive $F:C\to D$, write
$r_{P,F}^n,o_{P,F}^n,l_{P,F}^n$ for the three native computation charts.

 For actual families $P,Q$
and $\tau:F\to G$, the transported original homology comparison retains the
same unop dual coefficient map on both families.

Source: derived here. -/
theorem dualCohomologyComparison_coefficient (τ : F ⟶ G) (n : ℕ) :
    (dualCohomologyComparison P Q F n).hom ≫ dualCohomologyCoefficient Q τ n =
      dualCohomologyCoefficient P τ n ≫ (dualCohomologyComparison P Q G n).hom := by
  apply NatTrans.ext
  intro X
  apply (cancel_mono ((dualLeftDerivedIso Q G n).hom.app X)).1
  have hF := congrArg (fun t => t.app X) (dualLeftDerivedIso_comparison P Q F n)
  have hG := congrArg (fun t => t.app X) (dualLeftDerivedIso_comparison P Q G n)
  have hP := givenLeftDerived_coefficient (P X) τ n
  have hQ := givenLeftDerived_coefficient (Q X) τ n
  simp only [NatTrans.comp_app] at hF hG
  let a := (dualCohomologyComparison P Q F n).hom.app X
  let b := (dualCohomologyCoefficient Q τ n).app X
  let c := (dualLeftDerivedIso Q G n).hom.app X
  let d := (dualCohomologyCoefficient P τ n).app X
  let e := (dualCohomologyComparison P Q G n).hom.app X
  let lPF := (dualLeftDerivedIso P F n).hom.app X
  let lPG := (dualLeftDerivedIso P G n).hom.app X
  let lQF := (dualLeftDerivedIso Q F n).hom.app X
  let δ := ((NatTrans.leftDerived τ.op n).unop).app X
  change (a ≫ b) ≫ c = (d ≫ e) ≫ c
  have hQ' : b ≫ c = lQF ≫ δ := hQ
  have hF' : a ≫ lQF = lPF := hF
  have hG' : e ≫ c = lPG := hG
  have hP' : d ≫ lPG = lPF ≫ δ := hP
  calc
    (a ≫ b) ≫ c = a ≫ (b ≫ c) := Category.assoc _ _ _
    _ = a ≫ (lQF ≫ δ) := by rw [hQ']
    _ = (a ≫ lQF) ≫ δ := (Category.assoc _ _ _).symm
    _ = lPF ≫ δ := by rw [hF']
    _ = d ≫ lPG := hP'.symm
    _ = d ≫ (e ≫ c) := by rw [hG']
    _ = (d ≫ e) ≫ c := (Category.assoc _ _ _).symm

end CategoryTheory.InjectiveResolution.Selected.Dual
