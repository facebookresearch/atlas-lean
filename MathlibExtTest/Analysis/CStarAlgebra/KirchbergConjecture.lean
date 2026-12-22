/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.CStarAlgebra.KirchbergConjecture

/-! # Tests of the group-ring involution, the full norm, and separation of tensor norms -/

@[expose] public section

open MonoidAlgebra FullGroupCStarAlgebra
open scoped TensorProduct FullGroupCStarAlgebra

noncomputable section

private abbrev F := FreeGroup (Fin 2)

-- The adjoint reverses a product of the two distinct generators and conjugates its coefficient.
example (z : ℂ) :
    star (single (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) z) =
      single ((FreeGroup.of (1 : Fin 2))⁻¹ * (FreeGroup.of 0)⁻¹) (star z) := by
  rw [star_single, mul_inv_rev]

-- In the actual completion a free word multiplied by a scalar has exactly the scalar's norm.
example (g : F) (z : ℂ) :
    ‖((fullSeminorm F).toCompletion (single g z) : FullGroupCStarAlgebra F)‖ = ‖z‖ :=
  ((fullSeminorm F).norm_toCompletion _).trans (fullSeminorm_single g z)

-- The zero seminorm is not an admissible tensor norm even for scalar factors.
example : (0 : Seminorm ℂ (ℂ ⊗[ℂ] ℂ)) ∉ CStarAlgebra.tensorNorms ℂ ℂ := by
  rintro ⟨p, hsep, hp⟩
  let t := (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)
  have hzero : p t = 0 := congrArg (fun q : Seminorm ℂ (ℂ ⊗[ℂ] ℂ) => q t) hp
  have he := congrArg (TensorProduct.lid ℂ ℂ) (hsep t hzero)
  simp [t] at he

-- Two different admissible norms on the intended tensor square would disprove the proposition.
example {p q : Seminorm ℂ (FullGroupCStarAlgebra F ⊗[ℂ] FullGroupCStarAlgebra F)}
    (hp : p ∈ CStarAlgebra.tensorNorms (FullGroupCStarAlgebra F) (FullGroupCStarAlgebra F))
    (hq : q ∈ CStarAlgebra.tensorNorms (FullGroupCStarAlgebra F) (FullGroupCStarAlgebra F))
    (hne : p ≠ q) : ¬ CStarAlgebra.KirchbergConjecture := by
  intro h
  obtain ⟨n, _, hn⟩ := CStarAlgebra.kirchbergConjecture_iff_existsUnique.mp h
  exact hne ((hn p hp).trans (hn q hq).symm)
