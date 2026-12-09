/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Astrophysics.VirialTheorem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests of the stellar virial theorem

A unit-radius star with unit gravitational constant and constant unit density has pressure
`MathlibExtTest.Physics.VirialTheorem.pressure`. The tests use its gravitational energy
`MathlibExtTest.Physics.VirialTheorem.gravitationalEnergy` and internal energy
`MathlibExtTest.Physics.VirialTheorem.internalEnergy` to check the virial identity, positive
total energy below the binding threshold, negative total energy above it, zero total energy
at the threshold, and both monatomic identities.
`MathlibExtTest.Physics.VirialTheorem.mass` computes the enclosed mass, and
`MathlibExtTest.Physics.VirialTheorem.model` verifies the stellar hypotheses and applies
the theorem to this model.

Sources: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht
University (September 2011), Section 2.3, Eqs. (2.23)–(2.24), (2.30)–(2.34), and (2.25)–(2.27);
Queen's University Belfast, PHY412 *Stellar Structure and Evolution*, [Lecture 3][qub],
the virial theorem.

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf
[qub]: https://star.pst.qub.ac.uk/~sjs/teaching/stellarevol/index.html
-/

open MeasureTheory Set Real

namespace MathlibExtTest.Physics.VirialTheorem

private noncomputable def pressure (r : ℝ) : ℝ := (2 * π / 3) * (1 - r ^ 2)

private noncomputable def gravitationalEnergy : ℝ :=
  -∫ r in (0 : ℝ)..1,
    (1 * (∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * (1 : ℝ)) / r) *
      (4 * π * r ^ 2 * (1 : ℝ))

private noncomputable def internalEnergy (γ : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, 4 * π * r ^ 2 * (1 : ℝ) * (pressure r / ((γ - 1) * 1))

private theorem mass (r : ℝ) :
    (∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * (1 : ℝ)) = 4 * π * r ^ 3 / 3 := by
  simp only [mul_one, intervalIntegral.integral_const_mul, integral_pow]
  ring

private theorem model :
    3 * (∫ r in (0 : ℝ)..1, 4 * π * r ^ 2 * pressure r) = -gravitationalEnergy ∧
    gravitationalEnergy < 0 ∧
    ∀ γ : ℝ, 1 < γ →
      internalEnergy γ = -gravitationalEnergy / (3 * (γ - 1)) ∧
      internalEnergy γ + gravitationalEnergy =
        (3 * γ - 4) / (3 * (γ - 1)) * gravitationalEnergy ∧
      (internalEnergy γ + gravitationalEnergy < 0 ↔ (4 : ℝ) / 3 < γ) ∧
      (γ = (4 : ℝ) / 3 → internalEnergy γ + gravitationalEnergy = 0) ∧
      (γ = (5 : ℝ) / 3 →
        internalEnergy γ = -gravitationalEnergy / 2 ∧
          internalEnergy γ + gravitationalEnergy = gravitationalEnergy / 2) := by
  have hP : ContDiffOn ℝ 1 pressure (Icc 0 1) :=
    (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))).contDiffOn
  have hPR : pressure 1 = 0 := by norm_num [pressure]
  have hM : 0 < ∫ s in (0 : ℝ)..1, 4 * π * s ^ 2 * (1 : ℝ) := by
    rw [mass]
    positivity
  have hHydro : ∀ r ∈ Ioc (0 : ℝ) 1,
      derivWithin pressure (Icc 0 1) r =
        -1 * (∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * (1 : ℝ)) * 1 / r ^ 2 := by
    intro r hr
    have hd : HasDerivAt pressure (-(4 * π / 3) * r) r := by
      change HasDerivAt (fun r : ℝ => (2 * π / 3) * (1 - r ^ 2)) (-(4 * π / 3) * r) r
      convert (((hasDerivAt_const r (1 : ℝ)).fun_sub
        ((hasDerivAt_id r).fun_pow 2)).const_mul (2 * π / 3)) using 1
      · rfl
      · norm_num
        ring
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) r
      ⟨hr.1.le, hr.2⟩), mass]
    field_simp [hr.1.ne']
  have h := MathlibExt.Physics.virial_theorem (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) (fun _ => 1) pressure continuousOn_const
    (by intro r hr; norm_num) hM hP hPR hHydro
  refine ⟨h.1, h.2.1, ?_⟩
  intro γ hγ
  apply h.2.2 γ hγ
  intro r hr
  have hn : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  dsimp
  field_simp [hn]

example : 3 * (∫ r in (0 : ℝ)..1, 4 * π * r ^ 2 * pressure r) =
    -gravitationalEnergy ∧ gravitationalEnergy < 0 :=
  ⟨model.1, model.2.1⟩

example : 0 < internalEnergy ((7 : ℝ) / 6) + gravitationalEnergy := by
  have h := (model.2.2 ((7 : ℝ) / 6) (by norm_num)).2.1
  norm_num at h
  rw [h]
  exact neg_pos.mpr model.2.1

example : internalEnergy ((3 : ℝ) / 2) + gravitationalEnergy < 0 := by
  exact ((model.2.2 ((3 : ℝ) / 2) (by norm_num)).2.2.1).2 (by norm_num)

example : internalEnergy ((4 : ℝ) / 3) + gravitationalEnergy = 0 :=
  (model.2.2 ((4 : ℝ) / 3) (by norm_num)).2.2.2.1 rfl

example : internalEnergy ((5 : ℝ) / 3) = -gravitationalEnergy / 2 ∧
    internalEnergy ((5 : ℝ) / 3) + gravitationalEnergy = gravitationalEnergy / 2 :=
  (model.2.2 ((5 : ℝ) / 3) (by norm_num)).2.2.2.2 rfl

end MathlibExtTest.Physics.VirialTheorem
