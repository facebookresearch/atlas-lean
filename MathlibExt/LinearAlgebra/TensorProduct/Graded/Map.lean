/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
public import Mathlib.RingTheory.GradedAlgebra.AlgHom

/-!
# Functoriality of the graded tensor product

For graded algebra maps `f : 𝒜 →ₐᵍ[R] 𝒜'` and `g : ℬ →ₐᵍ[R] ℬ'` over a commutative ring `R`,
`GradedTensorProduct.map f g : 𝒜 ᵍ⊗[R] ℬ →ₐ[R] 𝒜' ᵍ⊗[R] ℬ'` is the algebra map of Mathlib's
Koszul-signed graded tensor products sending `a ⊗ b` to `f a ⊗ g b`. It preserves identities and
composition.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace GradedTensorProduct

variable {R ι : Type*} [CommSemiring ι] [DecidableEq ι] [Module ι (Additive ℤˣ)] [CommRing R]
variable {A A' A'' B B' B'' : Type*}
variable [Ring A] [Ring A'] [Ring A''] [Ring B] [Ring B'] [Ring B'']
variable [Algebra R A] [Algebra R A'] [Algebra R A''] [Algebra R B] [Algebra R B'] [Algebra R B'']
variable {𝒜 : ι → Submodule R A} {𝒜' : ι → Submodule R A'} {𝒜'' : ι → Submodule R A''}
variable {ℬ : ι → Submodule R B} {ℬ' : ι → Submodule R B'} {ℬ'' : ι → Submodule R B''}
variable [GradedAlgebra 𝒜] [GradedAlgebra 𝒜'] [GradedAlgebra 𝒜'']
variable [GradedAlgebra ℬ] [GradedAlgebra ℬ'] [GradedAlgebra ℬ'']

/-- The graded tensor product of graded algebra maps `f : 𝒜 →ₐᵍ[R] 𝒜'` and `g : ℬ →ₐᵍ[R] ℬ'`
over a commutative ring `R`. All four gradings have the same index `ι`, a commutative semiring
with decidable equality acting on signs through `Module ι (Additive ℤˣ)`, as for Mathlib's graded
tensor product. It is the `R`-algebra map `𝒜 ᵍ⊗[R] ℬ →ₐ[R] 𝒜' ᵍ⊗[R] ℬ'` lifting `a ↦ f a ⊗ 1`
and `b ↦ 1 ⊗ g b`, which sends `a ⊗ b` to `f a ⊗ g b`. -/
def map (f : 𝒜 →ₐᵍ[R] 𝒜') (g : ℬ →ₐᵍ[R] ℬ') : (𝒜 ᵍ⊗[R] ℬ) →ₐ[R] (𝒜' ᵍ⊗[R] ℬ') :=
  lift 𝒜 ℬ ((includeLeft 𝒜' ℬ').comp f.toAlgHom) ((includeRight 𝒜' ℬ').comp g.toAlgHom)
    fun _ _ a b ↦ ((liftEquiv 𝒜' ℬ').symm (AlgHom.id R (𝒜' ᵍ⊗[R] ℬ'))).property
      ⟨f a, f.map_mem a.2⟩ ⟨g b, g.map_mem b.2⟩

/-- The graded tensor product of graded algebra maps sends `a ⊗ b` to `f a ⊗ g b`. -/
@[simp]
theorem map_tmul (f : 𝒜 →ₐᵍ[R] 𝒜') (g : ℬ →ₐᵍ[R] ℬ') (a : A) (b : B) :
    map f g (a ᵍ⊗ₜ[R] b) = f a ᵍ⊗ₜ[R] g b :=
  tmul_one_mul_one_tmul 𝒜' ℬ' (f a) (g b)

/-- The graded tensor product of identity graded algebra maps is the identity. -/
@[simp]
theorem map_id :
    map (GradedAlgHom.id R 𝒜) (GradedAlgHom.id R ℬ) = AlgHom.id R (𝒜 ᵍ⊗[R] ℬ) := by
  apply algHom_ext
  · ext a
    exact map_tmul _ _ a 1
  · ext b
    exact map_tmul _ _ 1 b

/-- The graded tensor product of graded algebra maps preserves composition:
`map (f'.comp f) (g'.comp g) = (map f' g').comp (map f g)`. -/
theorem map_comp (f' : 𝒜' →ₐᵍ[R] 𝒜'') (f : 𝒜 →ₐᵍ[R] 𝒜') (g' : ℬ' →ₐᵍ[R] ℬ'')
    (g : ℬ →ₐᵍ[R] ℬ') : map (f'.comp f) (g'.comp g) = (map f' g').comp (map f g) := by
  apply algHom_ext
  · ext a
    change map (f'.comp f) (g'.comp g) (a ᵍ⊗ₜ[R] 1) = map f' g' (map f g (a ᵍ⊗ₜ[R] 1))
    simp only [map_tmul, GradedAlgHom.comp_apply]
  · ext b
    change map (f'.comp f) (g'.comp g) (1 ᵍ⊗ₜ[R] b) = map f' g' (map f g (1 ᵍ⊗ₜ[R] b))
    simp only [map_tmul, GradedAlgHom.comp_apply]

end GradedTensorProduct
