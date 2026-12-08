/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitude

/-!
# Naturality of the top Milnor isomorphism

For towers with uniform stage upper bound a, the Milnor injection
identifies the map on R¹lim H^a(K_n) with the map on H^(a+1)(holim K).
The top isomorphism is therefore natural in maps of towers.

In degree a+1, every stage projection and the Milnor edge map are zero.
A nonzero top obstruction class consequently has a nonzero homotopy-limit
image whose projection to every stage is zero.
Stagewise quasi-isomorphisms preserve the uniform cohomological upper bound.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialMilnorAmplitudeMaps

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

open SequentialMilnorAmplitude

@[reassoc]
theorem topIso_naturality {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ}
    (hK : StageLE K a) (hL : StageLE L a) (f : K ⟶ L) :
    SequentialCoefficient.derivedOne.map (sequentialHomologyTowerMap f a) ≫ (topIso L a hL).hom =
      (topIso K a hK).hom ≫ homologyMap (sequentialHomotopyLimitMap f) (a + 1) :=
  SequentialHolimDerivedMilnor.injection_naturality f a (a + 1) (by omega)

theorem top_stage_zero {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ}
    (hK : StageLE K a) (n : ℕ) :
    homologyMap (SequentialHolimTriangles.stage K n) (a + 1) = 0 :=
  (hK n (a + 1) (by omega)).eq_of_tgt _ _

theorem top_edge_zero {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ} (hK : StageLE K a) :
    SequentialHolimDerivedMilnor.edge K a (a + 1) (by omega) = 0 :=
  (limit_endpoint_isZero hK (by omega)).eq_of_tgt _ _

/-- Stagewise quasi-isomorphisms preserve the uniform cohomological upper bound. -/
theorem StageLE_of_stage_quasiIso {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ}
    (hK : StageLE K a) (f : K ⟶ L) [∀ n : ℕ, QuasiIso (f.app (op n))] : StageLE L a := by
  intro n q hq
  exact (Iso.isZero_iff (isoOfQuasiIsoAt (f.app (op n)) q)).mp (hK n q hq)

end CochainComplex.SequentialMilnorAmplitudeMaps
