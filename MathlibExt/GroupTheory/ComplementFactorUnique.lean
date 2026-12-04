/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Uniqueness of the complement factor in a double coset of a normal subgroup

Let `H` be a normal subgroup and `Q` a subgroup with `H ⊓ Q = ⊥`. If `g ∈ H q H` and `g ∈ H q' H` with
`q, q' ∈ Q`, then `q = q'`.

## Main declarations

* `Subgroup.eq_of_mem_doubleCoset_of_inf_eq_bot`
-/

@[expose] public section

namespace Subgroup

/-- For `H` normal with `H ⊓ Q = ⊥`, if `g = h₂ q h₁⁻¹` and `g = h₂' q' h₁'⁻¹` with `hᵢ, hᵢ' ∈ H` and
`q, q' ∈ Q`, then `q = q'`. -/
theorem eq_of_mem_doubleCoset_of_inf_eq_bot
    {G : Type*} [Group G]
    (H Q : Subgroup G)
    (hH : H.Normal)
    (hHQ : H ⊓ Q = ⊥)
    {g q q' : G}
    (hq : q ∈ Q)
    (hq' : q' ∈ Q)
    (hdec : ∃ h₁ ∈ H, ∃ h₂ ∈ H, h₂ * q * h₁⁻¹ * g⁻¹ = 1)
    (hdec' : ∃ h₁ ∈ H, ∃ h₂ ∈ H, h₂ * q' * h₁⁻¹ * g⁻¹ = 1) :
    q = q' := by
  rcases hdec with ⟨h₁, hh₁, h₂, hh₂, heq⟩
  rcases hdec' with ⟨h₁', hh₁', h₂', hh₂', heq'⟩
  have heqg : h₂ * q * h₁⁻¹ = g := by
    calc
      h₂ * q * h₁⁻¹ = (h₂ * q * h₁⁻¹ * g⁻¹) * g := by simp
      _ = 1 * g := by rw [heq]
      _ = g := by simp
  have heqg' : h₂' * q' * h₁'⁻¹ = g := by
    calc
      h₂' * q' * h₁'⁻¹ = (h₂' * q' * h₁'⁻¹ * g⁻¹) * g := by simp
      _ = 1 * g := by rw [heq']
      _ = g := by simp
  have hgq : g * q⁻¹ ∈ H := by
    rw [← heqg]
    have hconj : q * h₁⁻¹ * q⁻¹ ∈ H :=
      hH.conj_mem h₁⁻¹ (H.inv_mem hh₁) q
    simpa [mul_assoc] using H.mul_mem hh₂ hconj
  have hgq' : g * q'⁻¹ ∈ H := by
    rw [← heqg']
    have hconj : q' * h₁'⁻¹ * q'⁻¹ ∈ H :=
      hH.conj_mem h₁'⁻¹ (H.inv_mem hh₁') q'
    simpa [mul_assoc] using H.mul_mem hh₂' hconj
  have hdiffH : q * q'⁻¹ ∈ H := by
    have hmem := H.mul_mem (H.inv_mem hgq) hgq'
    simpa using hmem
  have hdiffQ : q * q'⁻¹ ∈ Q := Q.mul_mem hq (Q.inv_mem hq')
  have hdiffInf : q * q'⁻¹ ∈ H ⊓ Q := ⟨hdiffH, hdiffQ⟩
  have hdiff_one : q * q'⁻¹ = 1 := by
    have hbot : q * q'⁻¹ ∈ (⊥ : Subgroup G) := by
      rw [← hHQ]
      exact hdiffInf
    simpa using hbot
  calc
    q = (q * q'⁻¹) * q' := by simp
    _ = 1 * q' := by rw [hdiff_one]
    _ = q' := by simp

end Subgroup
