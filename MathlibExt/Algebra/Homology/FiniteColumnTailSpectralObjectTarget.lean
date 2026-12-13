/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexTarget
public import MathlibExt.Algebra.Homology.FiniteColumnProductTailPostcomposition
public import MathlibExt.Algebra.Homology.ResolutionProductTailSpectralObject

/-!
# Exact target comparison of finite-column product-tail spectral objects

Finite resolution-column support gives the chosen source and target totals.
Their tail comparisons extend to the entire extended-integer diagram, with the
original total at the top and zero at the bottom. The interval quotient and
connecting maps then identify the two whole spectral objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows HomologicalComplex
open CategoryTheory.Abelian.SpectralObject

universe uD vD uE vE

namespace HomologicalComplex₂

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ))
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))
  (b : ℤ) (hupper : ∀ q r : ℤ, b ≤ r → IsZero ((K.X q).X r))

local notation "KH" => H.op.mapBicomplexInt K
local notation "HC" => H.mapHomologicalComplex (.up ℤ)

local instance sourceTotal : K.HasTotal (.down ℤ) :=
  hasTotal_map_of_finiteColumns K (𝟭 D) hz b hupper
local instance mappedTotal : KH.HasTotal (.down ℤ) := hasTotal_map_of_finiteColumns K H hz b hupper

/-- The tail comparison includes both endpoints of the original filtration. -/
def finiteColumnTailEIntTargetComponent (i : EInt) :
    HC.obj (K.dualResolutionTailEIntFunctor.obj i) ≅ KH.dualResolutionTailEIntFunctor.obj i := by
  induction i using WithBotTop.rec with
  | bot =>
    exact (HC.map_isZero (isZero_zero (CochainComplex D ℤ))).iso
      (isZero_zero (CochainComplex E ℤ))
  | coe i => exact finiteColumnProductTailIso K H hz b hupper (-i)
  | top => exact finiteColumnProductTotalIso K H hz b hupper

/-- The full tail diagram comparison preserves the original cutoff and total-inclusion maps. -/
def finiteColumnTailEIntTargetIso :
    K.dualResolutionTailEIntFunctor ⋙ HC ≅ KH.dualResolutionTailEIntFunctor :=
  NatIso.ofComponents (finiteColumnTailEIntTargetComponent K H hz b hupper)
    (fun {i j} f => by
      have hf := leOfHom f
      induction i using WithBotTop.rec <;> induction j using WithBotTop.rec
      all_goals try simp at hf
      all_goals dsimp only [Functor.comp_map, finiteColumnTailEIntTargetComponent,
        dualResolutionTailEIntFunctor, Functor.integerCoconeEIntExtension]
      all_goals first
      | simp only [Functor.map_id, Functor.map_zero, Category.id_comp, Category.comp_id,
          zero_comp, comp_zero]
      | exact finiteColumnProductTailIso_cut K H hz b hupper _ _ (by omega)
      | exact finiteColumnProductTailIso_inclusion K H hz b hupper _)

/-- Exact target transport compares every original interval quotient of the chosen tails. -/
def finiteColumnTailIntervalTargetIso (S : ComposableArrows EInt 1) :
    HC.obj ((intervalQuotientFunctor K.dualResolutionTailEIntFunctor).obj S) ≅
      (intervalQuotientFunctor KH.dualResolutionTailEIntFunctor).obj S :=
  PreservesCokernel.iso HC (K.dualResolutionTailEIntFunctor.map S.hom) ≪≫
    cokernel.mapIso (HC.map (K.dualResolutionTailEIntFunctor.map S.hom))
      (KH.dualResolutionTailEIntFunctor.map S.hom)
      ((finiteColumnTailEIntTargetIso K H hz b hupper).app (S.obj' 0))
      ((finiteColumnTailEIntTargetIso K H hz b hupper).app (S.obj' 1))
      ((finiteColumnTailEIntTargetIso K H hz b hupper).hom.naturality S.hom)

/-- The interval comparison retains the original upper-tail quotient projection. -/
@[reassoc]
theorem finiteColumnTailIntervalTargetIso_π (S : ComposableArrows EInt 1) :
    HC.map (cokernel.π (K.dualResolutionTailEIntFunctor.map S.hom)) ≫
        (finiteColumnTailIntervalTargetIso K H hz b hupper S).hom =
      (finiteColumnTailEIntTargetIso K H hz b hupper).hom.app (S.obj' 1) ≫
        cokernel.π (KH.dualResolutionTailEIntFunctor.map S.hom) := by
  change HC.map (cokernel.π (K.dualResolutionTailEIntFunctor.map S.hom)) ≫
    ((PreservesCokernel.iso HC (K.dualResolutionTailEIntFunctor.map S.hom)).hom ≫
      cokernel.map _ _ _ _ _) = _
  rw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]

private def tailDiagramSpectralIso :
    ofMonicComplexDiagram (K.dualResolutionTailEIntFunctor ⋙ HC)
      (fun f => by letI := K.dualResolutionTailEIntFunctor_map_mono f; infer_instance) ≅
        KH.dualResolutionTailSpectralObject where
  hom := ofMonicComplexDiagramMap
    (fun f => by letI := K.dualResolutionTailEIntFunctor_map_mono f; infer_instance)
    (fun f => KH.dualResolutionTailEIntFunctor_map_mono f)
    (finiteColumnTailEIntTargetIso K H hz b hupper).hom
  inv := ofMonicComplexDiagramMap
    (fun f => KH.dualResolutionTailEIntFunctor_map_mono f)
    (fun f => by letI := K.dualResolutionTailEIntFunctor_map_mono f; infer_instance)
    (finiteColumnTailEIntTargetIso K H hz b hupper).inv
  hom_inv_id := by
    rw [← ofMonicComplexDiagramMap_comp,
      (finiteColumnTailEIntTargetIso K H hz b hupper).hom_inv_id, ofMonicComplexDiagramMap_id]
  inv_hom_id := by
    rw [← ofMonicComplexDiagramMap_comp,
      (finiteColumnTailEIntTargetIso K H hz b hupper).inv_hom_id, ofMonicComplexDiagramMap_id]

/-- The whole spectral object is compared through the same original interval
quotients and boundaries. -/
def finiteColumnTailSpectralObjectTargetIso :
    K.dualResolutionTailSpectralObject.mapFunctor H ≅ KH.dualResolutionTailSpectralObject := by
  exact ofMonicComplexDiagramTargetIso K.dualResolutionTailEIntFunctor H
    (fun f => K.dualResolutionTailEIntFunctor_map_mono f) ≪≫
      tailDiagramSpectralIso K H hz b hupper

/-- Each interval component is the original exact homology comparison and chosen interval map. -/
@[simp]
theorem finiteColumnTailSpectralObjectTargetIso_hom_app (n : ℤ)
    (S : ComposableArrows EInt 1) :
    ((finiteColumnTailSpectralObjectTargetIso K H hz b hupper).hom.hom n).app S =
      ((((intervalQuotientFunctor K.dualResolutionTailEIntFunctor).obj S).sc n).
        mapHomologyIso H).inv ≫
          homologyMap (finiteColumnTailIntervalTargetIso K H hz b hupper S).hom n := by
  simp only [finiteColumnTailSpectralObjectTargetIso, Iso.trans_hom, SpectralObject.comp_hom,
    NatTrans.comp_app, ofMonicComplexDiagramTargetIso_hom_app,
    intervalHomologyTargetIso_hom_app, tailDiagramSpectralIso,
    ofMonicComplexDiagramMap_hom_app, Category.assoc, ← homologyMap_comp]
  all_goals rfl

/-- Every original spectral-object boundary commutes with the constructed target comparison. -/
@[reassoc]
theorem finiteColumnTailSpectralObjectTargetIso_δ {i j k : EInt} (f : i ⟶ j) (g : j ⟶ k)
    (n n' : ℤ) (hn : n + 1 = n') :
    H.map (K.dualResolutionTailSpectralObject.δ f g n n' hn) ≫
        ((finiteColumnTailSpectralObjectTargetIso K H hz b hupper).hom.hom n').app (mk₁ f) =
      ((finiteColumnTailSpectralObjectTargetIso K H hz b hupper).hom.hom n).app (mk₁ g) ≫
        KH.dualResolutionTailSpectralObject.δ f g n n' hn :=
  (finiteColumnTailSpectralObjectTargetIso K H hz b hupper).hom.comm n n' hn f g

end HomologicalComplex₂
