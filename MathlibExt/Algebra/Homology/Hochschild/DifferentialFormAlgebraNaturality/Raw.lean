/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.DifferentialFormAlgebraNaturality

/-!
# Algebra naturality of raw coefficient form projections

Let k be a commutative ring, A,B commutative k-algebras, and M,N
compatible coefficient modules over A,B. For a unital k-algebra map
g : A → B and a k-linear f : M → N with f(a • m)=g(a) • f(m),
the Hochschild word map and the coefficient differential-form map
commute with the projection m⊗(a₁,…,aₙ) ↦ m⊗(da₁∧⋯∧daₙ).
All ground, algebra and coefficient carrier universes are independent.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

universe uk uA uB uM uN

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable {k : Type uk} [CommRing k]
  {A : Type uA} {B : Type uB} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]
  {M : Type uM} {N : Type uN} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module B N]
  [SMulCommClass k A M] [SMulCommClass k B N]
  [IsScalarTower k A M] [IsScalarTower k B N]

/-- For independent commutative k-algebras A,B and compatible coefficient
modules M,N, let g : A →ₐ[k] B and f : M →ₗ[k] N satisfy
f(a • m)=g(a) • f(m). In every degree n, the raw Hochschild word map
f⊗g^{⊗n} and the coefficient form map f⊗∧ⁿΩ(g) commute with the
form projections. This is an equality of k-linear maps on the original
carriers; no common-universe, flatness or rationality premise is required. -/
theorem coefficientFormProjection_algebra
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    (coefficientFormAlgebraLinearMap g f hf n).comp
        (coefficientFormProjection k A M n) =
      (coefficientFormProjection k B N n).comp
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n) := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro a
  change coefficientFormAlgebraLinearMap g f hf n
      (coefficientFormProjection k A M n (m ⊗ₜ[k] PiTensorProduct.tprod k a)) =
    coefficientFormProjection k B N n
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n
        (m ⊗ₜ[k] PiTensorProduct.tprod k a))
  rw [coefficientFormProjection_tprod,
    coefficientFormAlgebraLinearMap_differentialWord,
    ModuleCat.Algebra.Hochschild.linearMap_tprod,
    coefficientFormProjection_tprod]
  rfl

end ModuleCat.Algebra.Hochschild.Symmetric
