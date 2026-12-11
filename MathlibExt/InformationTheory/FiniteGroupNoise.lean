/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.SymmetricChannelCapacity

namespace InformationTheory

private theorem mulRow_apply {G : Type*} [Group G] (ν : PMF G) (x y : G) :
    (ν.map (x * ·)) y = ν (x⁻¹ * y) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (x⁻¹ * y)]
  · simp
  · intro z hz
    simp only [ite_eq_right_iff]
    intro h
    exact (hz (by rw [h, inv_mul_cancel_left])).elim

/-- **Mutual information of a finite group noise channel.** Let $X$ be uniform on a finite
group $G$, and let $Z$ be independent with any distribution. Then $XZ$ is uniform and
$I(X;XZ)=\log_2 |G|-H(Z)$ bits. The noise multiplies on the right; the group need not be
abelian.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §3.3, Example 3.7. -/
public theorem uniform_group_noise_information {G : Type*} [Group G] [Fintype G] (ν : PMF G) :
    let U := PMF.uniformFintype G
    let W := fun x : G => ν.map (x * ·)
    U.bind W = U ∧ finiteMutualInformation (U.bind fun x => (W x).map (Prod.mk x)) =
      Real.logb 2 (Fintype.card G) - shannonEntropy ν := by
  classical
  dsimp only
  have hs (y : G) : (∑ x : G, (ν.map (x * ·)) y) = 1 := by
    simp only [mulRow_apply]
    let e := (Equiv.inv G).trans (Equiv.mulRight y)
    calc ∑ x : G, ν (x⁻¹ * y) = ∑ z, ν z := e.sum_comp ν
         _ = 1 := by simpa only [tsum_fintype] using ν.tsum_coe
  have h1 : ν.map ((1 : G) * ·) = ν := by
    rw [show ((1 : G) * ·) = (id : G → G) from funext one_mul, PMF.map_id]
  constructor
  · ext y
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformFintype_apply, ← Finset.mul_sum, hs, mul_one]
  · have hrow (x : G) : ∃ e : G ≃ G, ν.map (x * ·) = (ν.map ((1 : G) * ·)).map e :=
      ⟨Equiv.mulLeft x, by rw [h1]; rfl⟩
    simpa only [h1] using (weaklySymmetric_finiteMutualInformation_max
      (fun x : G => ν.map (x * ·)) 1 hrow (fun y z => (hs y).trans (hs z).symm)).2

end InformationTheory
