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
# Cohomological intervals for sequential homotopy limits

If every stage has cohomology zero below b, then holim K also has
cohomology zero below b. A uniform stage interval [b,a] therefore gives
the homotopy limit the interval [b,a+1].

The sharper interval [b,a] holds exactly when R¹lim H^a(K_n) vanishes.
The hypotheses are bounds on stage cohomology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialMilnorAmplitudeBands

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

open SequentialMilnorAmplitude

def StageGE (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (b : ℤ) : Prop :=
  ∀ n : ℕ, ∀ q : ℤ, q < b → IsZero ((K.obj (op n)).homology q)
def HolimGE (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (b : ℤ) : Prop :=
  ∀ q : ℤ, q < b → IsZero ((sequentialHomotopyLimit K).homology q)

def StageBand (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (b a : ℤ) : Prop := StageGE K b ∧ StageLE K a
def HolimBand (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (b a : ℤ) : Prop := HolimGE K b ∧ HolimLE K a

theorem lower_bound {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {b : ℤ} (hK : StageGE K b) : HolimGE K b := by
  intro q hq
  let S := SequentialHolimDerivedMilnor.shortComplex K (q - 1) q (by omega)
  have hS := SequentialHolimDerivedMilnor.shortExact K (q - 1) q (by omega)
  have hleft : IsZero S.X₁ := SequentialMilnorZeroEndpoints.derivedOne_isZero _
    (fun n => hK n (q - 1) (by omega))
  have hright : IsZero S.X₃ := SequentialMilnorZeroEndpoints.limit_isZero _ (fun n => hK n q hq)
  exact hS.exact.isZero_X₂ (hleft.eq_of_src _ _) (hright.eq_of_tgt _ _)

theorem one_step_band {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {b a : ℤ} (hK : StageBand K b a) :
    HolimBand K b (a + 1) := ⟨lower_bound hK.1, one_step hK.2⟩

theorem sharp_band {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {b a : ℤ} (hK : StageBand K b a)
    (hTop : IsZero (topObstruction K a)) : HolimBand K b a :=
  ⟨lower_bound hK.1, sharp hK.2 hTop⟩

theorem sharp_band_iff_top_isZero {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {b a : ℤ}
    (hK : StageBand K b a) : HolimBand K b a ↔ IsZero (topObstruction K a) :=
  ⟨fun h => (sharp_iff_top_isZero hK.2).mp h.2, fun h => sharp_band hK h⟩

end CochainComplex.SequentialMilnorAmplitudeBands
