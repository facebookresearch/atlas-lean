/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorZeroEndpoints
public meta import Lean.Elab.Tactic.Omega

/-!
# Upper cohomological bounds for sequential homotopy limits

Let C be abelian with enough injectives and exact countable products.
For a tower K of cochain complexes, the Milnor short exact sequence is
0 → R¹lim H^(q-1)(K_n) → H^q(holim K) → lim H^q(K_n) → 0.
If H^q(K_n) = 0 for every n and q > a, then H^q(holim K) = 0 for q > a+1.

The Milnor injection gives R¹lim H^a(K_n) ≅ H^(a+1)(holim K).
Thus vanishing above a is equivalent to vanishing of this top obstruction.
There is no lower cohomological bound in the hypotheses.
Applying these results to RΓ requires a separate identification with holim K.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialMilnorAmplitude

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

def StageLE (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (a : ℤ) : Prop :=
  ∀ n : ℕ, ∀ q : ℤ, a < q → IsZero ((K.obj (op n)).homology q)

def HolimLE (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (a : ℤ) : Prop :=
  ∀ q : ℤ, a < q → IsZero ((sequentialHomotopyLimit K).homology q)

abbrev topObstruction (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (a : ℤ) :=
  SequentialCoefficient.derivedOne.obj (sequentialHomologyTower K a)

theorem limit_endpoint_isZero {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a q : ℤ}
    (hK : StageLE K a) (hq : a < q) : IsZero (limit (sequentialHomologyTower K q)) :=
  SequentialMilnorZeroEndpoints.limit_isZero _ (fun n => hK n q hq)

theorem derived_endpoint_isZero {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a q : ℤ}
    (hK : StageLE K a) (hq : a < q) :
    IsZero (SequentialCoefficient.derivedOne.obj (sequentialHomologyTower K q)) :=
  SequentialMilnorZeroEndpoints.derivedOne_isZero _ (fun n => hK n q hq)

/-- Under the uniform stage upper bound, the Milnor injection identifies
R¹lim H^a(K_n) with H^(a+1)(holim K). -/
def topIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (a : ℤ) (hK : StageLE K a) :
    topObstruction K a ≅ (sequentialHomotopyLimit K).homology (a + 1) := by
  let S := SequentialHolimDerivedMilnor.shortComplex K a (a + 1) (by omega)
  have hS := SequentialHolimDerivedMilnor.shortExact K a (a + 1) (by omega)
  have hright : IsZero S.X₃ := limit_endpoint_isZero hK (by omega)
  haveI : Epi S.f := hS.exact.epi_f (hright.eq_of_tgt _ _)
  haveI : Mono S.f := hS.mono_f
  exact asIso S.f

@[simp]
theorem topIso_hom (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (a : ℤ) (hK : StageLE K a) :
    (topIso K a hK).hom = SequentialHolimDerivedMilnor.injection K a (a + 1) (by omega) := rfl

/-- Both actual Milnor endpoints vanish above the one-step bound. -/
theorem one_step {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ} (hK : StageLE K a) : HolimLE K (a + 1) := by
  intro q hq
  let S := SequentialHolimDerivedMilnor.shortComplex K (q - 1) q (by omega)
  have hS := SequentialHolimDerivedMilnor.shortExact K (q - 1) q (by omega)
  have hleft : IsZero S.X₁ := derived_endpoint_isZero hK (by omega)
  have hright : IsZero S.X₃ := limit_endpoint_isZero hK (by omega)
  exact hS.exact.isZero_X₂ (hleft.eq_of_src _ _) (hright.eq_of_tgt _ _)

/-- Vanishing of R¹lim H^a(K_n) removes the possible cohomology in degree a+1. -/
theorem sharp {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ} (hK : StageLE K a)
    (hTop : IsZero (topObstruction K a)) : HolimLE K a := by
  intro q hq
  by_cases heq : q = a + 1
  · subst q
    exact (Iso.isZero_iff (topIso K a hK)).mp hTop
  · exact one_step hK q (by omega)

theorem sharp_iff_top_isZero {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ} (hK : StageLE K a) :
    HolimLE K a ↔ IsZero (topObstruction K a) := by
  constructor
  · intro h
    exact (Iso.isZero_iff (topIso K a hK)).mpr (h (a + 1) (by omega))
  · exact sharp hK

end CochainComplex.SequentialMilnorAmplitude
