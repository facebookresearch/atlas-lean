/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Orientation
public import MathlibExt.LinearAlgebra.ExteriorPower.HodgeStarEuclidean

@[expose] public section

namespace MathlibExt.LinearAlgebra.HodgeStarCoframeWanted

open scoped InnerProductSpace RealInnerProductSpace
open MathlibExt.LinearAlgebra.HodgeStarEuclidean

/-- The Euclidean Hodge star in a positively oriented orthonormal coframe of `ℝⁿ`.
Here `M = Module.Dual ℝ E` is the algebraic dual of the standard Euclidean space `E`.
Its metric is the pullback of the Euclidean metric along the inverse Riesz equivalence,
using `LinearMap.toContinuousLinearMap` to identify algebraic and continuous covectors
in finite dimension. The hypothesis `hpos` compares the coframe with the dual of the
standard coordinate basis.

For `vol` taking the ordered top wedge `ω` to `1`, the star of the ordered wedge indexed
by `I` is its increasing complementary wedge multiplied by the sign of the permutation
listing `I` first and its complement second. Also `⋆1 = ω`, `⋆ω = 1`, and
`α ∧ ⋆β = ⟪α, β⟫ ω`. The final equality is in the exterior algebra, so no transport
between equal top degrees is required. `Fin n` uses indices `0, …, n - 1` in place of
`1, …, n`, preserving their order. The empty wedge is `1`, including when `n = 0`.

Sources: R. Sjamaar, *Manifolds and Differential Forms*, revised 2017, §2.4,
pp. 24–25 and Exercise 2.17(i), (iii), p. 29,
https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf;
F. Paulin, *Cours d'agrégation : algèbre et géométrie euclidienne et hermitienne*,
2025–26, §1.11, (23), and Exercise E.20 B(3)–(5),
https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf.
-/
public theorem_wanted hodgeStar_coframe (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin n)
    let M := Module.Dual ℝ E
    let rieszInverse : M ≃ₗ[ℝ] E :=
      (LinearMap.toContinuousLinearMap : M ≃ₗ[ℝ] StrongDual ℝ E).trans
        (InnerProductSpace.toDual ℝ E).toLinearEquiv.symm
    letI := NormedAddCommGroup.induced M E rieszInverse rieszInverse.injective
    letI := InnerProductSpace.induced rieszInverse
    ∀ (θ : OrthonormalBasis (Fin n) ℝ M)
      (hpos : θ.toBasis.orientation =
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.dualBasis.orientation)
      (vol : ⋀[ℝ]^(Module.finrank ℝ M) M ≃ₗ[ℝ] ℝ)
      (hvol : vol θ.toBasis.topVector = 1),
    let ω := θ.toBasis.topVector
    (∀ (k l : ℕ) (hkl : k + l = Module.finrank ℝ M) (I : Set.powersetCard (Fin n) k),
      exteriorPower.hodgeStar (innerₗ M) bijective_innerₗ vol hkl
        (θ.toBasis.exteriorPower k I) =
      ((Set.powersetCard.sign I : ℤ) : ℝ) •
        θ.toBasis.exteriorPower l (Set.powersetCard.compl
          (show l + k = Fintype.card (Fin n) by
            rw [← Module.finrank_eq_card_basis θ.toBasis]; omega) I)) ∧
    exteriorPower.hodgeStar (innerₗ M) bijective_innerₗ vol (Nat.zero_add _)
      (1 : ⋀[ℝ]^0 M) = ω ∧
    exteriorPower.hodgeStar (innerₗ M) bijective_innerₗ vol (Nat.add_zero _) ω =
      (1 : ⋀[ℝ]^0 M) ∧
    (∀ (k l : ℕ) (hkl : k + l = Module.finrank ℝ M) (α β : ⋀[ℝ]^k M),
      (exteriorPower.wedge ℝ M k l α
        (exteriorPower.hodgeStar (innerₗ M) bijective_innerₗ vol hkl β) :
          ExteriorAlgebra ℝ M) =
      (⟪α, β⟫_ℝ • ω : ⋀[ℝ]^(Module.finrank ℝ M) M))

end MathlibExt.LinearAlgebra.HodgeStarCoframeWanted
