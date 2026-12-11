/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BangBangChemoImmunotherapy
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for control-affine bang–bang extremals

The private theorem
`DomainsTest.Biology.CancerGenomics.BangBangChemoImmunotherapy.concrete_extremal`
applies
`Domains.Biology.CancerGenomics.BangBangChemoImmunotherapy.controlAffineHamiltonian_bangBang`
to dimension one, unit control vector fields, a unit costate, positive dose bounds `2` and `3`,
and treatment duration `1`. The state has derivative equal to the sum of the constant doses.
The examples exercise both signs and endpoint alternatives for each switching function, then
zero switching functions with an interior dose and independence for every real replacement dose.

## Main results

* `DomainsTest.Biology.CancerGenomics.BangBangChemoImmunotherapy.concrete_extremal`:
  the eight switching-function conclusions for this concrete family of extremals.

Source: B. S. Kidane, M. S. H. Motayed and S. Wang, *Optimal chemo-immunotherapy scheduling:
A hybrid QPSO–SQP approach with Michaelis–Menten pharmacodynamics*, arXiv:2609.11213 (2026),
Sections 2–3, "Structural contrast: control-affine vs. saturating pharmacodynamics",
https://doi.org/10.48550/arXiv.2609.11213; published in Discrete and Continuous Dynamical
Systems - B 38 (2026), 280–302, https://doi.org/10.3934/dcdsb.2026072.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.BangBangChemoImmunotherapy

open Set MeasureTheory
open scoped Matrix

private theorem concrete_extremal (A B u₀ v₀ : ℝ)
    (hu₀ : u₀ ∈ Icc 0 2) (hv₀ : v₀ ∈ Icc 0 3)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ (A + 1) * q.1 + (B + 1) * q.2)
      (Icc 0 2 ×ˢ Icc 0 3) (u₀, v₀)) :
    ∀ᵐ _t : ℝ ∂volume.restrict (Icc 0 1),
      (0 < A + 1 → u₀ = 0) ∧ (A + 1 < 0 → u₀ = 2) ∧
      (0 < B + 1 → v₀ = 0) ∧ (B + 1 < 0 → v₀ = 3) ∧
      (A + 1 ≠ 0 → u₀ = 0 ∨ u₀ = 2) ∧
      (B + 1 ≠ 0 → v₀ = 0 ∨ v₀ = 3) ∧
      (A + 1 = 0 → ∀ a : ℝ, A * a + B * v₀ + (a + v₀) =
        A * u₀ + B * v₀ + (u₀ + v₀)) ∧
      (B + 1 = 0 → ∀ b : ℝ, A * u₀ + B * b + (u₀ + b) =
        A * u₀ + B * v₀ + (u₀ + v₀)) := by
  have hlinear (a b : ℝ) :
      A * a + B * b + (a + b) = (A + 1) * a + (B + 1) * b := by ring
  have h :=
    Domains.Biology.CancerGenomics.BangBangChemoImmunotherapy.controlAffineHamiltonian_bangBang
    1 (fun _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 0)
    A B 2 3 1 (fun t _ ↦ (u₀ + v₀) * t) (fun _ _ ↦ 1)
    (fun _ ↦ u₀) (fun _ ↦ v₀) (by norm_num) (by norm_num) (by norm_num)
    aemeasurable_const aemeasurable_const
    (Filter.Eventually.of_forall (fun _ ↦ ⟨hu₀, hv₀⟩))
    (Filter.Eventually.of_forall (fun t ↦ hasDerivAt_pi.mpr (fun _ ↦ by
      simpa using (hasDerivAt_id t).const_mul (u₀ + v₀))))
    (Filter.Eventually.of_forall (fun _ ↦ by
      rw [isMinOn_iff]
      rintro ⟨a, b⟩ hab
      have hm := isMinOn_iff.mp hmin (a, b) hab
      simpa only [dotProduct, Fin.sum_univ_one, Pi.add_apply, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul, mul_one, one_mul, zero_add, hlinear] using hm))
  simpa only [dotProduct, Fin.sum_univ_one, Pi.add_apply, Pi.zero_apply,
    Pi.smul_apply, smul_eq_mul, mul_one, one_mul, zero_add] using h.2

example (u₀ v₀ : ℝ) (hu₀ : u₀ ∈ Icc 0 2) (hv₀ : v₀ ∈ Icc 0 3)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ q.1 - q.2)
      (Icc 0 2 ×ˢ Icc 0 3) (u₀, v₀)) :
    ∀ᵐ _t : ℝ ∂volume.restrict (Icc 0 1),
      u₀ = 0 ∧ v₀ = 3 ∧ (u₀ = 0 ∨ u₀ = 2) ∧ (v₀ = 0 ∨ v₀ = 3) := by
  have h := concrete_extremal 0 (-2) u₀ v₀ hu₀ hv₀ (by
    convert hmin using 1
    funext q
    ring)
  filter_upwards [h] with _t ht
  exact ⟨ht.1 (by norm_num), ht.2.2.2.1 (by norm_num),
    ht.2.2.2.2.1 (by norm_num), ht.2.2.2.2.2.1 (by norm_num)⟩

example (u₀ v₀ : ℝ) (hu₀ : u₀ ∈ Icc 0 2) (hv₀ : v₀ ∈ Icc 0 3)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ -q.1 + q.2)
      (Icc 0 2 ×ˢ Icc 0 3) (u₀, v₀)) :
    ∀ᵐ _t : ℝ ∂volume.restrict (Icc 0 1),
      u₀ = 2 ∧ v₀ = 0 ∧ (u₀ = 0 ∨ u₀ = 2) ∧ (v₀ = 0 ∨ v₀ = 3) := by
  have h := concrete_extremal (-2) 0 u₀ v₀ hu₀ hv₀ (by
    convert hmin using 1
    funext q
    ring)
  filter_upwards [h] with _t ht
  exact ⟨ht.2.1 (by norm_num), ht.2.2.1 (by norm_num),
    ht.2.2.2.2.1 (by norm_num), ht.2.2.2.2.2.1 (by norm_num)⟩

example (u₀ v₀ : ℝ) (hu₀ : u₀ ∈ Icc 0 2) (hv₀ : v₀ ∈ Icc 0 3)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ -q.2)
      (Icc 0 2 ×ˢ Icc 0 3) (u₀, v₀)) :
    ∀ᵐ _t : ℝ ∂volume.restrict (Icc 0 1),
      v₀ = 3 ∧ ∀ a : ℝ, (-1) * a + (-2) * v₀ + (a + v₀) =
        (-1) * u₀ + (-2) * v₀ + (u₀ + v₀) := by
  have h := concrete_extremal (-1) (-2) u₀ v₀ hu₀ hv₀ (by
    convert hmin using 1
    funext q
    ring)
  filter_upwards [h] with _t ht
  exact ⟨ht.2.2.2.1 (by norm_num), ht.2.2.2.2.2.2.1 (by norm_num)⟩

example (u₀ v₀ : ℝ) (hu₀ : u₀ ∈ Icc 0 2) (hv₀ : v₀ ∈ Icc 0 3)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ -q.1)
      (Icc 0 2 ×ˢ Icc 0 3) (u₀, v₀)) :
    ∀ᵐ _t : ℝ ∂volume.restrict (Icc 0 1),
      u₀ = 2 ∧ ∀ b : ℝ, (-2) * u₀ + (-1) * b + (u₀ + b) =
        (-2) * u₀ + (-1) * v₀ + (u₀ + v₀) := by
  have h := concrete_extremal (-2) (-1) u₀ v₀ hu₀ hv₀ (by
    convert hmin using 1
    funext q
    ring)
  filter_upwards [h] with _t ht
  exact ⟨ht.2.1 (by norm_num), ht.2.2.2.2.2.2.2 (by norm_num)⟩

example : IsMinOn (fun q : ℝ × ℝ ↦ q.1 - q.2)
    (Icc 0 2 ×ˢ Icc 0 3) (0, 3) := by
  rw [isMinOn_iff]
  rintro ⟨a, b⟩ hab
  dsimp
  linarith [hab.1.1, hab.2.2]

example : IsMinOn (fun q : ℝ × ℝ ↦ -q.1 + q.2)
    (Icc 0 2 ×ˢ Icc 0 3) (2, 0) := by
  rw [isMinOn_iff]
  rintro ⟨a, b⟩ hab
  dsimp
  linarith [hab.1.2, hab.2.1]

example : IsMinOn (fun q : ℝ × ℝ ↦ -q.2)
    (Icc 0 2 ×ˢ Icc 0 3) (1, 3) := by
  rw [isMinOn_iff]
  rintro ⟨a, b⟩ hab
  dsimp
  linarith [hab.2.2]

example : IsMinOn (fun q : ℝ × ℝ ↦ -q.1)
    (Icc 0 2 ×ˢ Icc 0 3) (2, 1) := by
  rw [isMinOn_iff]
  rintro ⟨a, b⟩ hab
  dsimp
  linarith [hab.1.2]

end DomainsTest.Biology.CancerGenomics.BangBangChemoImmunotherapy
