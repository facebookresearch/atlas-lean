/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.HodgeStarEuclidean

/-!
# Tests for the Hodge star on a Euclidean space
-/

@[expose] public section

open MathlibExt.LinearAlgebra.HodgeStarEuclidean
open scoped RealInnerProductSpace

namespace MathlibExtTest.LinearAlgebra.ExteriorPower.HodgeStarEuclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

-- The volume trivialisation of an orthonormal basis sends the top wedge to `1`, so it is a
-- legitimate normalisation for every statement below.
example (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :
    volumeEquivOfBasis b b.toBasis.topVector = 1 :=
  volumeEquivOfBasis_topVector b

-- `⋆1 = ω` and `⋆ω = 1`.
example (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :
    hodgeStar (volumeEquivOfBasis b) (Nat.zero_add _) (1 : ⋀[ℝ]^0 V) = b.toBasis.topVector :=
  hodgeStar_one_eq_topVector b _ (volumeEquivOfBasis_topVector b)

example (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :
    hodgeStar (volumeEquivOfBasis b) (Nat.add_zero _) b.toBasis.topVector = (1 : ⋀[ℝ]^0 V) :=
  hodgeStar_topVector b _ (volumeEquivOfBasis_topVector b) (Nat.add_zero _)

-- The pairing identity `α ∧ ⋆β = ⟪α, β⟫ ω`, read through the volume trivialisation.
example (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ V) (α β : ⋀[ℝ]^k V) :
    exteriorPower.wedgePairing (volumeEquivOfBasis b) hkl α
      (hodgeStar (volumeEquivOfBasis b) hkl β) = ⟪α, β⟫ :=
  wedgePairing_hodgeStar b _ (volumeEquivOfBasis_topVector b) hkl α β

-- The star is an isometry, and the double star is `(-1)^(k (n - k))`.
example (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ V) (x y : ⋀[ℝ]^k V) :
    ⟪hodgeStar (volumeEquivOfBasis b) hkl x, hodgeStar (volumeEquivOfBasis b) hkl y⟫ = ⟪x, y⟫ :=
  hodgeStar_isometry b _ (volumeEquivOfBasis_topVector b) hkl x y

example (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ V) (hlk : l + k = Module.finrank ℝ V) (x : ⋀[ℝ]^k V) :
    hodgeStar (volumeEquivOfBasis b) hlk (hodgeStar (volumeEquivOfBasis b) hkl x) =
      (-1 : ℝ) ^ (k * (Module.finrank ℝ V - k)) • x :=
  hodgeStar_hodgeStar_finrank b _ (volumeEquivOfBasis_topVector b) hkl hlk x

-- When the degree `k` is even the double star is the identity, whatever the complementary
-- degree.
example (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ V) (hlk : l + k = Module.finrank ℝ V) (hk : Even k)
    (x : ⋀[ℝ]^k V) :
    hodgeStar (volumeEquivOfBasis b) hlk (hodgeStar (volumeEquivOfBasis b) hkl x) = x := by
  rw [hodgeStar_hodgeStar b _ (volumeEquivOfBasis_topVector b) hkl hlk x,
    (hk.mul_right l).neg_one_pow, one_smul]

-- A concrete check of the signs in dimension two: on `1`-vectors the double star is minus the
-- identity, since the complementary degree is odd.
example (b : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2))) (hk : (1 : ℕ) + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : ⋀[ℝ]^1 (EuclideanSpace ℝ (Fin 2))) :
    hodgeStar (volumeEquivOfBasis b) hk (hodgeStar (volumeEquivOfBasis b) hk x) = -x := by
  rw [hodgeStar_hodgeStar b _ (volumeEquivOfBasis_topVector b) hk hk x]
  norm_num

-- The star of a basis wedge is the signed complementary basis wedge.
example (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) {k l : ℕ}
    (hkl : k + l = Module.finrank ℝ V)
    (hlk : l + k = Fintype.card (Fin (Module.finrank ℝ V)))
    (I : Set.powersetCard (Fin (Module.finrank ℝ V)) k) :
    hodgeStar (volumeEquivOfBasis b) hkl (b.toBasis.exteriorPower k I) =
      ((Set.powersetCard.sign I : ℤ) : ℝ) •
        b.toBasis.exteriorPower l (Set.powersetCard.compl hlk I) :=
  hodgeStar_basis b _ (volumeEquivOfBasis_topVector b) hkl hlk I

end MathlibExtTest.LinearAlgebra.ExteriorPower.HodgeStarEuclidean
