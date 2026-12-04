/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SymmetricChannelCapacity

open InformationTheory
open scoped BigOperators ENNReal

namespace MathlibExtTest.InformationTheory.SymmetricChannelCapacity

-- The characterization must apply to rectangular channels too. A channel whose rows are
-- all uniform on three symbols has maximum mutual information zero, not log₂ 3.
example (p : PMF (Fin 2)) :
    finiteMutualInformation
      (p.bind fun a => (PMF.uniformFintype (Fin 3)).map (Prod.mk a)) ≤ 0 := by
  have h := weaklySymmetric_finiteMutualInformation_max
    (fun _ : Fin 2 => PMF.uniformFintype (Fin 3)) 0
    (fun _ => ⟨Equiv.refl _, (PMF.map_id _).symm⟩)
    (by intro y z; simp only [PMF.uniformFintype_apply])
  have hu := (shannonEntropy_eq_logb_card_iff (PMF.uniformFintype (Fin 3))).2 rfl
  simpa only [hu, sub_self] using h.1 p

-- The channel itself witnesses that the output alphabet is nonempty. No separate
-- output `Nonempty` instance is needed to use the theorem from another module.
example {β : Type*} [Fintype β] (W : Fin 2 → PMF β)
    (hRow : ∀ a, ∃ e : β ≃ β, W a = (W 0).map e)
    (hCol : ∀ y z, (∑ a, W a y) = ∑ a, W a z) (p : PMF (Fin 2)) :
    finiteMutualInformation (p.bind fun a => (W a).map (Prod.mk a)) ≤
      Real.logb 2 (Fintype.card β) - shannonEntropy (W 0) :=
  (weaklySymmetric_finiteMutualInformation_max W 0 hRow hCol).1 p

-- With no crossover, the BSC sends a uniform bit without information loss.
example : finiteMutualInformation (bscJoint 0 (by simp) (PMF.uniformFintype (Fin 2))) = 1 := by
  simpa using (bsc_finiteMutualInformation_max (δ := 0) (by simp)).2

-- Complete erasure hides every input, not just the uniform input.
example (p : PMF (Fin 2)) :
    finiteMutualInformation (p.bind fun a => (erasureChannel 1 le_rfl a).map (Prod.mk a)) =
      0 := by
  simp [erasureChannel_finiteMutualInformation]

-- A uniform bit can carry information on the non-erasure event, whereas a constant
-- input carries none. This also checks the normalization in bits away from the endpoints.
example : finiteMutualInformation ((PMF.uniformFintype (Fin 2)).bind fun a =>
    (erasureChannel (1 / 2) (by norm_num) a).map (Prod.mk a)) = 1 / 2 := by
  rw [(bec_finiteMutualInformation_max (1 / 2) (by norm_num)).2]
  norm_num [ENNReal.toReal_div]

example (ε : ℝ≥0∞) (hε : ε ≤ 1) :
    finiteMutualInformation ((PMF.pure (1 : Fin 3)).bind fun a =>
      (erasureChannel ε hε a).map (Prod.mk a)) = 0 := by
  rw [erasureChannel_finiteMutualInformation, shannonEntropy_pure, mul_zero]

-- For the same input, the symbols marking a successful output and an erasure are distinct.
example (ε : ℝ≥0∞) (hε : ε ≤ 1) : erasureChannel ε hε (0 : Fin 2) (some 1) = 0 := by
  simp [erasureChannel_some]

-- A plain importing module can unfold the public erasure kernel at every output.
example (ε : ℝ≥0∞) (hε : ε ≤ 1) (x : Fin 2) (y : Option (Fin 2)) :
    erasureChannel ε hε x y = match y with
      | none => ε
      | some a => if a = x then 1 - ε else 0 := by
  unfold erasureChannel
  rw [PMF.ofFintype_apply]
  cases y with
  | none => rfl
  | some a => by_cases h : a = x <;> simp [h]

#print axioms InformationTheory.weaklySymmetric_finiteMutualInformation_max
#print axioms InformationTheory.bsc_finiteMutualInformation_max
#print axioms InformationTheory.bec_finiteMutualInformation_max

end MathlibExtTest.InformationTheory.SymmetricChannelCapacity
