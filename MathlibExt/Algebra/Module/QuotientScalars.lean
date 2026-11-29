/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua, Codex -/
module

public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Linear maps over quotient scalars for noncommutative rings

For a two-sided ideal `I` of a ring `R`, use Mathlib's canonical quotient action on any
`I`-annihilated module. An `R`-linear map between two such modules is also `R/I`-linear.
The construction needs no commutativity of `R` and leaves every coefficient value unchanged.
-/

@[expose] public section
noncomputable section

namespace Module.IsTorsionBySet

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] {I : Ideal R} [I.IsTwoSided]

/-- An original linear map is linear for the canonical quotient actions on both modules.
The scalar ring may be noncommutative; only the two-sided annihilating ideal is required. -/
def mapLinear (hM : Module.IsTorsionBySet R M I) (hN : Module.IsTorsionBySet R N I)
    (f : M →ₗ[R] N) :
    letI := hM.module
    letI := hN.module
    M →ₗ[R ⧸ I] N := by
  letI := hM.module
  letI := hN.module
  exact
    { toFun := fun x => f x
      map_add' := fun x y => f.map_add x y
      map_smul' := fun q x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        simpa only [RingHom.id_apply, Module.IsTorsionBySet.mk_smul] using f.map_smul r x }

@[simp]
theorem mapLinear_apply (hM : Module.IsTorsionBySet R M I)
    (hN : Module.IsTorsionBySet R N I) (f : M →ₗ[R] N) (x : M) :
    mapLinear hM hN f x = f x := rfl

end Module.IsTorsionBySet
