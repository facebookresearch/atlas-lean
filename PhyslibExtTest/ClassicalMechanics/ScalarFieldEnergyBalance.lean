/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Tests for scalar-field energy balance

For the traveling field `φ(t, x) = (t + x)²`, with `c = 1` and `ω₀ = 0`, the example
checks the field equation, both canonical current components, local conservation, and
an energy derivative of `8t + 4` on the nonempty interval `[0, 1]`.
For jointly `C²` solutions with `c = -2` and `ω₀ = 3`, the second example applies
`PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance.scalar_field_energy_balance_of_isOpen`
and derives the
quadratic current, strictly positive energy density wherever the field is nonzero,
and the explicit boundary-flux formula for the energy derivative on `[0, 1]`.

Source: David Tong, *Classical Field Theory*, §1.1.1, Eqs. (1.10)–(1.15);
§1.3.2, Eqs. (1.43)–(1.47); §1.3.1, Eqs. (1.34)–(1.35),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html.
The finite-interval balance is the one-dimensional specialization of the finite-volume flux law
(1.35) for this energy current.
-/

open Set
open PhyslibExt.ClassicalMechanics.ScalarField

namespace PhyslibExtTest.ClassicalMechanics.ScalarFieldEnergyBalance

example :
    let φ : ℝ × ℝ → ℝ := fun p => (p.1 + p.2) ^ 2
    let L : ℝ × ℝ × ℝ → ℝ := fun z => (z.2.1 ^ 2 - z.2.2 ^ 2) / 2
    let e : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).1
    let j : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).2
    (∀ p, timeTranslationCurrent φ L p =
      (4 * (p.1 + p.2) ^ 2, -4 * (p.1 + p.2) ^ 2)) ∧
    (∀ p, fderiv ℝ e p (1, 0) + fderiv ℝ j p (0, 1) = 0) ∧
    ∀ t, HasDerivAt (fun s => ∫ x in (0 : ℝ)..1, 4 * (s + x) ^ 2) (8 * t + 4) t := by
  let φ : ℝ × ℝ → ℝ := fun p => (p.1 + p.2) ^ 2
  let L : ℝ × ℝ × ℝ → ℝ := fun z => (z.2.1 ^ 2 - z.2.2 ^ 2) / 2
  let e : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).1
  let j : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).2
  change (∀ p, timeTranslationCurrent φ L p =
    (4 * (p.1 + p.2) ^ 2, -4 * (p.1 + p.2) ^ 2)) ∧
    (∀ p, fderiv ℝ e p (1, 0) + fderiv ℝ j p (0, 1) = 0) ∧
    ∀ t, HasDerivAt (fun s => ∫ x in (0 : ℝ)..1, 4 * (s + x) ^ 2) (8 * t + 4) t
  have hpartials (p : ℝ × ℝ) :
      fderiv ℝ φ p (1, 0) = 2 * (p.1 + p.2) ∧
      fderiv ℝ φ p (0, 1) = 2 * (p.1 + p.2) := by
    have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add hasFDerivAt_snd).pow 2
    simp only [Pi.add_apply] at hd
    dsimp only [φ]
    rw [hd.fderiv]
    simp; ring
  have hv : (fun q => fderiv ℝ φ q (1, 0)) = (fun q => 2 * (q.1 + q.2)) :=
    funext fun q => (hpartials q).1
  have hw : (fun q => fderiv ℝ φ q (0, 1)) = (fun q => 2 * (q.1 + q.2)) :=
    funext fun q => (hpartials q).2
  have hEL (p : ℝ × ℝ) :
      fderiv ℝ (fun q => fderiv ℝ φ q (1, 0)) p (1, 0) -
        1 ^ 2 * fderiv ℝ (fun q => fderiv ℝ φ q (0, 1)) p (0, 1) + 0 ^ 2 * φ p = 0 := by
    rw [hv, hw]
    have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add hasFDerivAt_snd).const_mul 2
    simp only [Pi.add_apply] at hd
    rw [hd.fderiv]
    simp
  have h := PhyslibExt.Physics.scalar_field_energy_balance 0 1 (by norm_num)
    univ isOpen_univ ordConnected_univ 1 0 (by norm_num) φ univ isOpen_univ
    (subset_univ _) (by dsimp [φ]; fun_prop) (fun p _ => hEL p)
  simp only [one_pow, one_mul, zero_pow two_ne_zero, zero_mul, sub_zero, add_zero] at h
  change (∀ p ∈ (univ : Set (ℝ × ℝ)),
    e p = (fderiv ℝ φ p (1, 0) ^ 2 + fderiv ℝ φ p (0, 1) ^ 2) / 2 ∧
      j p = -1 * fderiv ℝ φ p (1, 0) *
      fderiv ℝ φ p (0, 1) ∧ fderiv ℝ e p (1, 0) + fderiv ℝ j p (0, 1) = 0) ∧
    (∀ t ∈ (univ : Set ℝ), HasDerivAt (fun s => ∫ x in (0 : ℝ)..1, e (s, x))
      (j (t, 0) - j (t, 1)) t) at h
  have hform (p : ℝ × ℝ) :
      e p = 4 * (p.1 + p.2) ^ 2 ∧ j p = -4 * (p.1 + p.2) ^ 2 := by
    obtain ⟨he, hj, _⟩ := h.1 p (mem_univ p)
    constructor
    · rw [he, (hpartials p).1, (hpartials p).2]
      ring
    · rw [hj, (hpartials p).1, (hpartials p).2]
      ring
  refine ⟨?_, fun p => (h.1 p (mem_univ p)).2.2, ?_⟩
  · intro p
    exact Prod.ext (hform p).1 (hform p).2
  · intro t
    have hb := h.2 t (mem_univ t)
    have heq : e = fun p => 4 * (p.1 + p.2) ^ 2 := funext fun p => (hform p).1
    rw [heq, (hform (t, 0)).2, (hform (t, 1)).2] at hb
    convert hb using 1; ring

example (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hEL : ∀ p,
      fderiv ℝ (fun q => fderiv ℝ φ q (1, 0)) p (1, 0) -
        4 * fderiv ℝ (fun q => fderiv ℝ φ q (0, 1)) p (0, 1) + 9 * φ p = 0) :
    let φt : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (1, 0)
    let φx : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (0, 1)
    let L : ℝ × ℝ × ℝ → ℝ := fun z => (z.2.1 ^ 2 - 4 * z.2.2 ^ 2 - 9 * z.1 ^ 2) / 2
    (∀ p, timeTranslationCurrent φ L p =
      ((φt p ^ 2 + 4 * φx p ^ 2 + 9 * φ p ^ 2) / 2, -4 * φt p * φx p)) ∧
    (∀ p, φ p ≠ 0 → 0 < (timeTranslationCurrent φ L p).1) ∧
    ∀ t, HasDerivAt
      (fun s => ∫ x in (0 : ℝ)..1, (φt (s, x) ^ 2 + 4 * φx (s, x) ^ 2 +
        9 * φ (s, x) ^ 2) / 2)
      (4 * (φt (t, 1) * φx (t, 1) - φt (t, 0) * φx (t, 0))) t := by
  let φt : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (1, 0)
  let φx : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (0, 1)
  let L : ℝ × ℝ × ℝ → ℝ := fun z => (z.2.1 ^ 2 - 4 * z.2.2 ^ 2 - 9 * z.1 ^ 2) / 2
  let e : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).1
  let j : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).2
  have h :=
    PhyslibExt.ClassicalMechanics.ScalarFieldEnergyBalance.scalar_field_energy_balance_of_isOpen
      0 1 (by norm_num) univ isOpen_univ (-2) 3 φ univ isOpen_univ
    (subset_univ _) hφ.contDiffOn (fun p _ => by
      simpa only [show (-2 : ℝ) ^ 2 = 4 by norm_num, show (3 : ℝ) ^ 2 = 9 by norm_num]
        using hEL p)
  norm_num only at h
  change (∀ p ∈ (univ : Set (ℝ × ℝ)),
    e p = (φt p ^ 2 + 4 * φx p ^ 2 + 9 * φ p ^ 2) / 2 ∧
      j p = -4 * φt p * φx p ∧ fderiv ℝ e p (1, 0) + fderiv ℝ j p (0, 1) = 0) ∧
    (∀ t ∈ (univ : Set ℝ), HasDerivAt (fun s => ∫ x in (0 : ℝ)..1, e (s, x))
      (j (t, 0) - j (t, 1)) t) at h
  have hform (p : ℝ × ℝ) := h.1 p (mem_univ p)
  refine ⟨fun p => Prod.ext (hform p).1 (hform p).2.1, ?_, ?_⟩
  · intro p hp
    change 0 < e p
    rw [(hform p).1]
    nlinarith [sq_nonneg (φt p), sq_nonneg (φx p), sq_pos_of_ne_zero hp]
  · intro t
    have hb := h.2 t (mem_univ t)
    have heq : e = fun p => (φt p ^ 2 + 4 * φx p ^ 2 + 9 * φ p ^ 2) / 2 :=
      funext fun p => (hform p).1
    rw [heq, (hform (t, 0)).2.1, (hform (t, 1)).2.1] at hb
    convert hb using 1; ring

end PhyslibExtTest.ClassicalMechanics.ScalarFieldEnergyBalance
