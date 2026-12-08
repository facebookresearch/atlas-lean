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
# Original native holim edge computations when the preceding R1lim vanishes

The original Milnor row has zero left endpoint when the actual preceding
R1lim object is zero. Native exactness makes its original edge monomorphic,
and its original epimorphism gives an actual edge isomorphism. Every
chosen limit projection is then the original native stage cohomology map.

Native tower-map naturality retains these original edge computations.
This is a conditional computation from the actual Milnor endpoints, not
an assumed homology/limit comparison or inverse-limit exactness theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialMilnorAmplitudeEdge

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

def iso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j)
    (hLeft : IsZero (SequentialCoefficient.derivedOne.obj (sequentialHomologyTower K i))) :
    (sequentialHomotopyLimit K).homology j ≅ limit (sequentialHomologyTower K j) := by
  let S := SequentialHolimDerivedMilnor.shortComplex K i j h
  have hS := SequentialHolimDerivedMilnor.shortExact K i j h
  haveI : Mono S.g := hS.exact.mono_g (hLeft.eq_of_src _ _)
  haveI : Epi S.g := hS.epi_g
  exact asIso S.g

@[simp]
theorem iso_hom (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j)
    (hLeft : IsZero (SequentialCoefficient.derivedOne.obj (sequentialHomologyTower K i))) :
    (iso K i j h hLeft).hom = SequentialHolimDerivedMilnor.edge K i j h := rfl

@[reassoc]
theorem iso_projection (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j)
    (hLeft : IsZero (SequentialCoefficient.derivedOne.obj (sequentialHomologyTower K i))) (n : ℕ) :
    (iso K i j h hLeft).hom ≫ limit.π (sequentialHomologyTower K j) (op n) =
      homologyMap (SequentialHolimTriangles.stage K n) j :=
  SequentialHolimDerivedMilnor.edge_projection K i j h n

@[reassoc]
theorem iso_naturality {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (i j : ℤ) (h : i + 1 = j)
    (hK : IsZero (SequentialCoefficient.derivedOne.obj (sequentialHomologyTower K i)))
    (hL : IsZero (SequentialCoefficient.derivedOne.obj (sequentialHomologyTower L i))) (f : K ⟶ L) :
    homologyMap (sequentialHomotopyLimitMap f) j ≫ (iso L i j h hL).hom =
      (iso K i j h hK).hom ≫ limMap (sequentialHomologyTowerMap f j) :=
  SequentialHolimDerivedMilnor.edge_naturality f i j h

end CochainComplex.SequentialMilnorAmplitudeEdge
