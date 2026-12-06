/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.ConditionalMutualInformation

@[expose] public section

namespace InformationTheory.PolarTransformWanted

/-- The uniform probability law on the binary input alphabet. -/
noncomputable def fairBit : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ENNReal)⁻¹) (by
    rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel] <;> norm_num)

/-- Joint law of a binary-input channel and its uniform input. -/
noncomputable def uniformChannelJoint {Y : Type*} (W : Bool → PMF Y) : PMF (Bool × Y) :=
  fairBit.bind fun b ↦ (W b).map fun y ↦ (b, y)

/-- Symmetric capacity in bits, with uniform input. -/
noncomputable def symmetricCapacity {Y : Type*} [Fintype Y] (W : Bool → PMF Y) : ℝ :=
  finiteMutualInformation (uniformChannelJoint W)

/-- Joint law of independent uniform bits and two independent channel uses with inputs
`(u₁ XOR u₂, u₂)`. -/
noncomputable def polarJoint {Y : Type*} (W : Bool → PMF Y) :
    PMF ((Bool × Bool) × (Y × Y)) :=
  fairBit.bind fun u₁ ↦
    fairBit.bind fun u₂ ↦
      (W (Bool.xor u₁ u₂)).bind fun y₁ ↦
        (W u₂).map fun y₂ ↦ ((u₁, u₂), (y₁, y₂))

/-- Joint law of the minus input `u₁` and output `(y₁, y₂)`. -/
noncomputable def polarMinusJoint {Y : Type*} (W : Bool → PMF Y) : PMF (Bool × (Y × Y)) :=
  (polarJoint W).map fun t ↦ (t.1.1, t.2)

/-- Joint law of the plus input `u₂` and output `((y₁, y₂), u₁)`. -/
noncomputable def polarPlusJoint {Y : Type*} (W : Bool → PMF Y) :
    PMF (Bool × ((Y × Y) × Bool)) :=
  (polarJoint W).map fun t ↦ (t.1.2, t.2, t.1.1)

/-- For a binary-input discrete memoryless channel with a finite output alphabet, combining
two independent copies using independent uniform bits and `(u₁, u₂) ↦ (u₁ XOR u₂, u₂)`
gives synthetic channels satisfying `I(W⁻) + I(W⁺) = 2 I(W)` and `I(W⁻) ≤ I(W) ≤ I(W⁺)`.
The minus channel observes `(y₁, y₂)`; the plus channel also observes `u₁`. All capacities
are mutual information in bits under uniform input. Each `W b` is a normalized probability
law; the channel laws therefore already ensure that the output alphabet is nonempty.

Source: E. Arıkan, *Channel polarization: A method for constructing capacity-achieving codes
for symmetric binary-input memoryless channels*, IEEE Trans. Inform. Theory 55(7) (2009),
Section I-B and Proposition 5, equations (25) and (26), https://arxiv.org/abs/0807.3917v3. -/
private theorem_wanted polarTransformConservation {Y : Type*} [Fintype Y] (W : Bool → PMF Y) :
    (finiteMutualInformation (polarMinusJoint W) +
        finiteMutualInformation (polarPlusJoint W) = 2 * symmetricCapacity W) ∧
      finiteMutualInformation (polarMinusJoint W) ≤ symmetricCapacity W ∧
      symmetricCapacity W ≤ finiteMutualInformation (polarPlusJoint W)

end InformationTheory.PolarTransformWanted
