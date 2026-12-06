/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.InterstitialFluid.TwoSiteIdentifiability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests: the two-site identifiability of the plasma profile on the bolus profile `exp (-t)` for
`t ≥ 0`, which jumps at `t = 0`. Its ISF profile at rate `2` is `2 (exp (-t) - exp (-2t))`; the
plasma profile `2 exp (-2t)` at rate `1` gives the same ISF profile, so one site cannot tell these
two nonnegative profiles apart; two sites at rates `1` and `2` identify the bolus. -/

namespace DomainsTest.Biology.Biophysics.InterstitialFluid.TwoSiteIdentifiability

open Real Set
open MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment (effectConc)
open Domains.Biology.Biophysics.InterstitialFluid

-- A bolus at time `0`: the plasma profile `exp (-t)` for `t ≥ 0`, and `0` before.
private noncomputable def bolus (t : ℝ) : ℝ := if t < 0 then 0 else exp (-t)

-- The plasma profile `2 exp (-2t)` for `t ≥ 0`, and `0` before.
private noncomputable def bolus₂ (t : ℝ) : ℝ := if t < 0 then 0 else 2 * exp (-(2 * t))

/-- The bolus is a plasma profile, although it jumps at `t = 0`. -/
private theorem isPlasmaProfile_bolus : IsPlasmaProfile bolus := by
  refine ⟨fun t ht => ite_eq_left ht, ?_⟩
  have h : EqOn bolus (fun t => exp (-t)) (Ici 0) := fun t ht => ite_eq_right (not_lt.mpr ht)
  exact (Continuous.continuousOn (by fun_prop)).congr h

/-- The bolus is not the zero profile. -/
private theorem bolus_ne_zero : bolus ≠ 0 := fun h => by
  have h0 := congrFun h 0
  simp [bolus] at h0

/-- By the uniqueness of item 1, the ISF profile of the bolus at rate `2` is
`2 (exp (-t) - exp (-2t))` for `t ≥ 0`. -/
private theorem effectConc_two_bolus {t : ℝ} (ht : 0 ≤ t) :
    effectConc 2 0 bolus t = 2 * (exp (-t) - exp (-(2 * t))) := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => 2 * (exp (-s) - exp (-(2 * s))))
      (2 * (exp (-s) - 2 * (exp (-s) - exp (-(2 * s))))) s := by
    have h1 : HasDerivAt (fun s : ℝ => exp (-s)) (exp (-s) * (-1)) s := (hasDerivAt_neg s).exp
    have h2 : HasDerivAt (fun s : ℝ => exp (-(2 * s))) (exp (-(2 * s)) * (-(2 * 1))) s :=
      ((hasDerivAt_id s).const_mul 2).neg.exp
    exact ((h1.sub h2).const_mul 2).congr_deriv (by ring)
  refine ((plasma_identifiable_from_two_isf_sites.1 2 bolus isPlasmaProfile_bolus).2.2.2
    (fun s => 2 * (exp (-s) - exp (-(2 * s)))) ∅ countable_empty
    (Continuous.continuousOn (by fun_prop)) (by simp) (fun s hs _ => ?_) t ht).symm
  rw [show bolus s = exp (-s) from ite_eq_right (not_lt.mpr hs.le)]
  exact hd s

/-- The flip-flop of item 2: the plasma profile `2 exp (-2t)` at rate `1` and the bolus at rate `2`
give the same ISF profile. -/
example : effectConc 1 0 bolus₂ = effectConc 2 0 bolus := by
  obtain ⟨-, h, -⟩ :=
    plasma_identifiable_from_two_isf_sites.2.1 2 1 bolus two_pos one_pos isPlasmaProfile_bolus
  convert h using 2
  funext t
  rcases lt_or_ge t 0 with ht | ht
  · have h0 := (plasma_identifiable_from_two_isf_sites.1 2 bolus isPlasmaProfile_bolus).1 t ht.le
    simp [bolus, bolus₂, ht, h0]
  · simp only [bolus, bolus₂, not_lt.mpr ht, ↓reduceIte, effectConc_two_bolus ht]
    ring

/-- The two parameter values of the flip-flop differ, so with the example above they show that one
site does not identify the rate and the plasma profile, as item 2 says. -/
example : (2, bolus) ≠ ((1, bolus₂) : ℝ × (ℝ → ℝ)) := by
  simp [Prod.ext_iff]

/-- Items 3 and 4: at rates `1` and `2` the bolus gives two different ISF profiles, and any
parameter value that gives the same pair of profiles is the bolus at the same rates. -/
example {k₁ k₂ : ℝ} {CP : ℝ → ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk : k₁ ≠ k₂)
    (hCP : IsPlasmaProfile CP) (h₁ : effectConc k₁ 0 CP = effectConc 1 0 bolus)
    (h₂ : effectConc k₂ 0 CP = effectConc 2 0 bolus) :
    k₁ = 1 ∧ k₂ = 2 ∧ CP = bolus := by
  have hne : effectConc 1 0 bolus ≠ effectConc 2 0 bolus :=
    (plasma_identifiable_from_two_isf_sites.2.2.2.2.2 1 2 bolus one_pos two_pos (by norm_num)
      isPlasmaProfile_bolus).mpr bolus_ne_zero
  have h := plasma_identifiable_from_two_isf_sites.2.2.2.1
    (show ((k₁, k₂, CP) : ℝ × ℝ × (ℝ → ℝ)) ∈ _ from ⟨hk₁, hk₂, hCP, hk, by rwa [h₁, h₂]⟩)
    (show ((1, 2, bolus) : ℝ × ℝ × (ℝ → ℝ)) ∈ _ from
      ⟨one_pos, two_pos, isPlasmaProfile_bolus, by norm_num, hne⟩)
    (by simp only [h₁, h₂])
  simpa [Prod.ext_iff] using h

end DomainsTest.Biology.Biophysics.InterstitialFluid.TwoSiteIdentifiability
