/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SmartInjectiveCohomology
public import MathlibExt.Algebra.Homology.SequentialKInjectiveProducts
public import MathlibExt.Algebra.Homology.SequentialStrictHolimComparison

/-!
# An earned unbounded injective K-injective product-cone replacement

The literal compatible model units give a map from I to the actual inverse
limit of the bounded injective model tower. Its original Milnor row has zero
lim¹ of cohomology, by the earned split cohomology transitions. The native
eventual cohomology cone identifies the row's limit endpoint with Hq I, so
the original strict-limit unit is a quasi-isomorphism.

The actual complex product difference is epic by native fibration sections.
The existing strict-limit-to-native-holim comparison is therefore a
quasi-isomorphism. Composing the two original maps gives a unit into the
native product-difference cone shifted by minus one. Native product/cone
K-injectivity and product/biproduct injectivity earn its model properties.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SmartInjectiveModel

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]

def strictUnit (I : CochainComplex C ℤ) : I ⟶ limit (SmartInjectiveTower.tower I) :=
  limit.lift _ (SmartInjectiveTower.cone I)

@[reassoc]
theorem strictUnit_projection (I : CochainComplex C ℤ) (n : ℕ) :
    strictUnit I ≫ limit.π (SmartInjectiveTower.tower I) (op n) = SmartInjectiveTower.unitStage I n :=
  limit.lift_π _ _ _

def milnorRow (I : CochainComplex C ℤ) (q : ℤ) : ShortComplex C :=
  sequentialMilnorOfDegreeSections (SmartInjectiveTower.tower I)
    (SmartInjectiveTower.degreeSections I) (SmartInjectiveTower.degreeSections_id I)
    (q - 1) q (by change q - 1 + 1 = q; omega)

theorem milnorRow_shortExact (I : CochainComplex C ℤ) (q : ℤ) : (milnorRow I q).ShortExact :=
  sequentialMilnorOfDegreeSections_shortExact (SmartInjectiveTower.tower I)
    (SmartInjectiveTower.degreeSections I) (SmartInjectiveTower.degreeSections_id I) _ _ _

/-- The actual row edge is an isomorphism from proved cohomology lim¹ vanishing. -/
instance milnorRow_edge_isIso (I : CochainComplex C ℤ) (q : ℤ) : IsIso (milnorRow I q).g := by
  have hS := milnorRow_shortExact I q
  have hz : IsZero (milnorRow I q).X₁ := SmartInjectiveCohomology.limOne_isZero I (q - 1)
  haveI : Mono (milnorRow I q).g := hS.exact.mono_g (hz.eq_of_src _ 0)
  haveI : Epi (milnorRow I q).g := hS.epi_g
  exact isIso_of_mono_of_epi _

/-- Its literal factor is the already earned native cohomology-limit map. -/
@[reassoc]
theorem strictUnit_edge (I : CochainComplex C ℤ) (q : ℤ) :
    homologyMap (strictUnit I) q ≫ (milnorRow I q).g = SmartInjectiveCohomology.limitMap I q := by
  apply limit.hom_ext
  intro n
  dsimp only [milnorRow]
  rw [Category.assoc, sequentialMilnorOfDegreeSections_g_π, ← homologyMap_comp,
    strictUnit_projection, SmartInjectiveCohomology.limitMap_projection]

/-- The actual strict-limit map is a quasi-isomorphism, earned degree by degree. -/
theorem strictUnit_quasiIso (I : CochainComplex C ℤ) : QuasiIso (strictUnit I) := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI := milnorRow_edge_isIso I q
  haveI := SmartInjectiveCohomology.limitMap_isIso I q
  exact IsIso.of_isIso_fac_right (strictUnit_edge I q)

/-- The model is the original native shifted product-difference cone. -/
def model (I : CochainComplex C ℤ) : CochainComplex C ℤ :=
  sequentialHomotopyLimit (SmartInjectiveTower.tower I)

/-- The actual unit retains the original strict-limit and native cone-kernel maps. -/
def unit (I : CochainComplex C ℤ) : I ⟶ model I :=
  strictUnit I ≫ SequentialStrictHolimComparison.comparison (SmartInjectiveTower.tower I)

theorem unit_quasiIso (I : CochainComplex C ℤ) : QuasiIso (unit I) := by
  haveI := strictUnit_quasiIso I
  haveI := SequentialStrictHolimComparison.quasiIso_of_epi (SmartInjectiveTower.tower I)
    (SmartInjectiveTower.difference_epi I)
  dsimp only [unit]
  infer_instance

instance model_isKInjective (I : CochainComplex C ℤ) : (model I).IsKInjective := by
  haveI (n : ℕ) : ((SmartInjectiveTower.tower I).obj (op n)).IsKInjective :=
    SmartInjectiveTower.stage_isKInjective I n
  exact SequentialKInjectiveProducts.holim_isKInjective (SmartInjectiveTower.tower I)

instance model_injective (I : CochainComplex C ℤ) (i : ℤ) : Injective ((model I).X i) := by
  haveI (n : ℕ) (j : ℤ) : Injective (((SmartInjectiveTower.tower I).obj (op n)).X j) :=
    SmartInjectiveTower.stage_injective I n j
  exact SequentialKInjectiveProducts.holim_degree_injective (SmartInjectiveTower.tower I) i

/-- Every first native product coordinate is precisely its original model unit. -/
@[reassoc]
theorem unit_first_projection (I : CochainComplex C ℤ) (i : ℤ) (n : ℕ) :
    (unit I).f i ≫ sequentialHomotopyLimitFirst (SmartInjectiveTower.tower I) i ≫
        (Pi.π (fun n : ℕ => (SmartInjectiveTower.tower I).obj (op n)) n).f i =
      (SmartInjectiveTower.unitStage I n).f i := by
  have hp := congrArg (fun f => f.f i)
    (sequentialLimitToProduct_π (SmartInjectiveTower.tower I) n)
  simp only [HomologicalComplex.comp_f] at hp
  simp only [unit, HomologicalComplex.comp_f, Category.assoc,
    SequentialStrictHolimComparison.comparison_first_assoc]
  rw [hp]
  exact congrArg (fun f => f.f i) (strictUnit_projection I n)

/-- A sufficiently low successor cut gives a mono first coordinate in every
degree, so the actual unbounded model unit is a monomorphism. -/
theorem unit_mono (I : CochainComplex C ℤ) : Mono (unit I) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  let n : ℕ := (-i).toNat
  haveI := SmartInjectiveTower.successor_unit_mono I n
  haveI : IsIso ((SmartTruncationTower.projection I (n + 1)).f i) :=
    SmartTruncationTower.projection_component_isIso I (n + 1) i (by dsimp [n]; omega)
  haveI : Mono ((SmartInjectiveTower.unitStage I (n + 1)).f i) := by
    dsimp only [SmartInjectiveTower.unitStage]
    rw [HomologicalComplex.comp_f]
    infer_instance
  haveI : Mono ((unit I).f i ≫ sequentialHomotopyLimitFirst (SmartInjectiveTower.tower I) i ≫
      (Pi.π (fun n : ℕ => (SmartInjectiveTower.tower I).obj (op n)) (n + 1)).f i) := by
    rw [unit_first_projection]
    infer_instance
  exact mono_of_mono ((unit I).f i) _

@[reassoc]
theorem unit_second (I : CochainComplex C ℤ) (i : ℤ) :
    (unit I).f i ≫ sequentialHomotopyLimitSecond (SmartInjectiveTower.tower I) i = 0 := by
  simp only [unit, HomologicalComplex.comp_f, Category.assoc,
    SequentialStrictHolimComparison.comparison_second, CategoryTheory.Limits.comp_zero]

end CochainComplex.SmartInjectiveModel
