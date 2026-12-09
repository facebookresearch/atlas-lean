/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Electromagnetism.ElectricMagneticDeflection
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests of electric-slab and magnetic-circle deflection

With unit mass, speed, slab length and magnetic field, and a screen one unit beyond the
slab, the theorem gives positive, zero and negative electric deflection. A concrete
magnetic trajectory tests the entire-circle conclusion and reaches a point away from entry.

Source: H. Becquerel, “Déviation du rayonnement du radium dans un champ électrique”,
*Comptes rendus hebdomadaires des séances de l'Académie des sciences* 130 (1900), 809–815,
especially 811–812. Historical charge measurements: P. Curie and M. P. Curie, “Sur la charge
électrique des rayons déviables du radium”, ibid. 130 (1900), 647–650.
-/

open Set Matrix Real

namespace MathlibExtTest.Physics.ElectricMagneticDeflection

private noncomputable def magneticPosition (q t : ℝ) : Fin 3 → ℝ :=
  ![sin (q * t) / q, (cos (q * t) - 1) / q, 0]

private noncomputable def magneticVelocity (q t : ℝ) : Fin 3 → ℝ :=
  ![cos (q * t), -sin (q * t), 0]

private theorem magneticPosition_deriv {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
    HasDerivAt (magneticPosition q) (magneticVelocity q t) t := by
  have ht := (hasDerivAt_id t).const_mul q
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert! ht.sin.div_const q using 1
    simp [magneticVelocity, hq]
  · convert! (ht.cos.sub_const 1).div_const q using 1
    simp [magneticVelocity]
    field_simp
  · exact hasDerivAt_const t 0

private theorem magneticVelocity_deriv (q t : ℝ) :
    HasDerivAt (magneticVelocity q) (q • (magneticVelocity q t ⨯₃ ![0, 0, 1])) t := by
  have ht := (hasDerivAt_id t).const_mul q
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert! ht.cos using 1
    simp [magneticVelocity, cross_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · convert! ht.sin.neg using 1
    simp [magneticVelocity, cross_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simpa [magneticVelocity, cross_apply] using hasDerivAt_const t (0 : ℝ)

private theorem screen_and_circle {q E : ℝ} (hq : |q| = 1)
    (x u : ℝ → Fin 3 → ℝ)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (u t) (Ici 0) t)
    (hu : ContinuousOn u (Ici 0)) (hx₀ : x 0 = 0) (hu₀ : u 0 = ![1, 0, 0])
    (hElectric : ∀ t ∈ Ioo 0 1, HasDerivAt u ((q * E) • ![0, 1, 0]) t)
    (hFree : ∀ t ∈ Ioi 1, HasDerivAt u 0 t) (hExit : x 1 0 = 1) :
    x 2 = ![2, 3 * (q * E) / 2, 0] ∧
      (∃ c : Fin 3 → ℝ, range (magneticPosition q) =
        {p | (p - c) ⬝ᵥ ![0, 0, 1] = 0 ∧ √((p - c) ⬝ᵥ (p - c)) = 1}) ∧
      (E ≠ 0 → SignType.sign q = SignType.sign (x 2 1 / E)) := by
  have hq₀ : q ≠ 0 := by intro h; simp [h] at hq
  have result := MathlibExt.Physics.electric_magnetic_deflection
    (q := q) (m := 1) (v := 1) (ℓ := 1) (h := 1) (E := E) (B := 1) (τ := 1)
    hq₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) x u (magneticPosition q) (magneticVelocity q)
    hx hu hx₀ hu₀ (by simpa using hElectric) hFree hExit ![0, 0, 1]
    (by simp [dotProduct, Fin.sum_univ_succ])
    (by simp [magneticVelocity, dotProduct, Fin.sum_univ_succ])
    (magneticPosition_deriv hq₀) (by simp [magneticPosition])
    (by simp [magneticVelocity]) (by simpa using magneticVelocity_deriv q)
  have hs := result.2.2.2.1
  have hc := result.2.2.2.2.1.2
  have hsign := result.2.2.2.2.2
  have hc' : ∃ c : Fin 3 → ℝ, range (magneticPosition q) =
      {p | (p - c) ⬝ᵥ ![0, 0, 1] = 0 ∧ √((p - c) ⬝ᵥ (p - c)) = 1} := by
    simpa only [one_mul, mul_one, div_one, hq] using hc
  refine ⟨?_, hc', fun hE => ?_⟩
  · ext i
    fin_cases i
    · convert! hs.2.1 using 1 <;> norm_num
    · have h := hs.2.2.2
      norm_num at h
      change x 2 1 = 3 * (q * E) / 2
      rw [h]
      ring
    · convert! hs.2.2.1 using 1
      norm_num
  · convert! (hsign hE).2.2.2.2 using 1
    norm_num

example (x u : ℝ → Fin 3 → ℝ)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (u t) (Ici 0) t)
    (hu : ContinuousOn u (Ici 0)) (hx₀ : x 0 = 0) (hu₀ : u 0 = ![1, 0, 0])
    (hElectric : ∀ t ∈ Ioo 0 1, HasDerivAt u (![0, 1, 0]) t)
    (hFree : ∀ t ∈ Ioi 1, HasDerivAt u 0 t) (hExit : x 1 0 = 1) :
    x 2 1 = 3 / 2 ∧ 0 < x 2 1 ∧
      ∃ c : Fin 3 → ℝ, range (magneticPosition 1) =
        {p | (p - c) ⬝ᵥ ![0, 0, 1] = 0 ∧ √((p - c) ⬝ᵥ (p - c)) = 1} := by
  have h := screen_and_circle (q := 1) (E := 1) (by norm_num)
    x u hx hu hx₀ hu₀ (by simpa using hElectric) hFree hExit
  refine ⟨by simpa using congrFun h.1 1, ?_, h.2.1⟩
  rw [h.1]
  norm_num

example (x u : ℝ → Fin 3 → ℝ)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (u t) (Ici 0) t)
    (hu : ContinuousOn u (Ici 0)) (hx₀ : x 0 = 0) (hu₀ : u 0 = ![1, 0, 0])
    (hElectric : ∀ t ∈ Ioo 0 1, HasDerivAt u 0 t)
    (hFree : ∀ t ∈ Ioi 1, HasDerivAt u 0 t) (hExit : x 1 0 = 1) :
    x 2 = ![2, 0, 0] := by
  have h := screen_and_circle (q := 1) (E := 0) (by norm_num)
    x u hx hu hx₀ hu₀ (by simpa using hElectric) hFree hExit
  simpa using h.1

example (x u : ℝ → Fin 3 → ℝ)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (u t) (Ici 0) t)
    (hu : ContinuousOn u (Ici 0)) (hx₀ : x 0 = 0) (hu₀ : u 0 = ![1, 0, 0])
    (hElectric : ∀ t ∈ Ioo 0 1, HasDerivAt u (-![0, 1, 0]) t)
    (hFree : ∀ t ∈ Ioi 1, HasDerivAt u 0 t) (hExit : x 1 0 = 1) :
    x 2 1 = -(3 / 2) ∧ x 2 1 < 0 ∧ SignType.sign (x 2 1) = -1 := by
  have h := screen_and_circle (q := -1) (E := 1) (by norm_num)
    x u hx hu hx₀ hu₀ (by simpa using hElectric) hFree hExit
  refine ⟨?_, ?_, ?_⟩
  · calc
      x 2 1 = 3 * ((-1) * 1) / 2 := congrFun h.1 1
      _ = -(3 / 2) := by ring
  · rw [h.1]
    norm_num
  · simpa using (h.2.2 (by norm_num)).symm

example : magneticPosition 1 (π / 2) = ![1, -1, 0] := by
  simp [magneticPosition]

example (x u y w : ℝ → Fin 3 → ℝ)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (u t) (Ici 0) t)
    (hu : ContinuousOn u (Ici 0)) (hx₀ : x 0 = 0) (hu₀ : u 0 = ![3, 0, 0])
    (hElectric : ∀ t ∈ Ioo 0 2, HasDerivAt u (-3 • ![0, 1, 0]) t)
    (hFree : ∀ t ∈ Ioi 2, HasDerivAt u 0 t) (hExit : x 2 0 = 6)
    (b : Fin 3 → ℝ) (hb : √(b ⬝ᵥ b) = 2) (hPerp : w 0 ⬝ᵥ b = 0)
    (hy : ∀ t, HasDerivAt y (w t) t) (hy₀ : y 0 = 0) (hw₀ : w 0 = ![3, 0, 0])
    (hLorentz : ∀ t, HasDerivAt w (-(w t ⨯₃ b)) t) :
    72 / (|x (7 / 3) 1| * 3) = 3 ∧
      72 / (|x (7 / 3) 1| * 9) = 1 ∧
      SignType.sign (x (7 / 3) 1 / 3) = -1 := by
  have result := MathlibExt.Physics.electric_magnetic_deflection
    (q := -2) (m := 2) (v := 3) (ℓ := 6) (h := 1) (E := 3) (B := 2) (τ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) x u y w hx hu hx₀ hu₀
    (by convert! hElectric using 1; norm_num) hFree hExit b hb hPerp
    hy hy₀ hw₀ (by simpa using hLorentz)
  have h := result.2.2.2.2.2 (by norm_num)
  have hv := h.2.1
  have hqm := h.2.2.2.1
  have hsign := h.2.2.2.2
  norm_num at hv hqm hsign
  refine ⟨?_, hqm.symm, hsign.symm⟩
  convert! hv.symm using 1
  ring

end MathlibExtTest.Physics.ElectricMagneticDeflection
