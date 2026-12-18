/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyQuotientMixedNaturality

/-!
# Native quotient-layer coefficient actions from actual family commutation

An actual endomorphism d commuting with each original aⱼ preserves their
simultaneous kernel. It therefore acts on the original quotient through native
mapQ. Products, sums and powers remain the existing native quotient maps,
while actual intertwiners give naturality of these actions between quotient
layers. No global centralizer, action-ring homomorphism or expected quotient
operator is constructed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.RelationKernelLattice

universe uR vM vN uJ uK

variable {R : Type uR} [Ring R]
  {M : Type vM} [AddCommGroup M] [Module R M]
  {N : Type vN} [AddCommGroup N] [Module R N]
  {J : Type uJ} {K : Type uK}

/-- **An actual commuting coefficient endomorphism preserves the original simultaneous kernel.**
For a:J→End M and d:End M with d aⱼ=aⱼ d, every x∈⋂ker a satisfies
aⱼ(d x)=d(aⱼx)=0. The required quotient-kernel containment is earned from
these actual operator squares, not supplied as an expected invariant layer.

Source: derived here.
-/
theorem commutingFamilyEnd_kernel_containment
    (a : J → Module.End R M) (d : Module.End R M)
    (hd : ∀ j, d * a j = a j * d) :
    (⨅ j, (a j).ker) ≤ (⨅ j, (a j).ker).comap d :=
  familyIntertwiner_kernel_containment a a id d hd

/-- **The native quotient action retains the actual original coefficient representative.**
For a,d,hd and original x:M, native mapQ(d) on M/⋂ker a sends [x] to [d x].
This is the existing native quotient map with earned containment, and creates
no second End-action or centralizer factory.

Source: derived here.
-/
theorem commutingFamilyEnd_nativeMapQ_mk
    (a : J → Module.End R M) (d : Module.End R M)
    (hd : ∀ j, d * a j = a j * d) (x : M) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ j, (a j).ker) d
        (commutingFamilyEnd_kernel_containment a d hd) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (d x) := rfl

/-- **Actual coefficient intertwiners give native quotient-action naturality.**
For a,b,u with the needed common-kernel containment, d on M and e on N
preserving their kernels, and actual u d=e u, the native quotient map of u
intertwines the native quotient maps of d and e. The ambient square is the
only action compatibility premise; no quotient square or exact functor is supplied.

Source: derived here.
-/
theorem containedFamilyEnd_nativeMapQ_naturality
    (a : J → Module.End R M) (b : K → Module.End R N) (u : M →ₗ[R] N)
    (hu : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u)
    (d : Module.End R M) (e : Module.End R N)
    (hd : (⨅ j, (a j).ker) ≤ (⨅ j, (a j).ker).comap d)
    (he : (⨅ k, (b k).ker) ≤ (⨅ k, (b k).ker).comap e)
    (h : u.comp d = e.comp u) :
    (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hu).comp
        (Submodule.mapQ (⨅ j, (a j).ker) (⨅ j, (a j).ker) d hd) =
      (Submodule.mapQ (⨅ k, (b k).ker) (⨅ k, (b k).ker) e he).comp
        (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hu) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (⨅ j, (a j).ker).mkQ_surjective q
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun h x)

/-- **Native quotient actions of actual commuting coefficients preserve ordinary powers.**
For d commuting with each aⱼ, the earned kernel invariance supplies native
mapQ for dᵏ. Native mapQ_pow gives mapQ(dᵏ)=mapQ(d)ᵏ on the same original
quotient layer, preserving ordinary noncommutative End multiplication and every k:ℕ.

Source: derived here.
-/
theorem commutingFamilyEnd_nativeMapQ_pow
    (a : J → Module.End R M) (d : Module.End R M)
    (hd : ∀ j, d * a j = a j * d) (k : ℕ) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ j, (a j).ker) (d ^ k)
        ((⨅ j, (a j).ker).le_comap_pow_of_le_comap
          (commutingFamilyEnd_kernel_containment a d hd) k) =
      (Submodule.mapQ (⨅ j, (a j).ker) (⨅ j, (a j).ker) d
        (commutingFamilyEnd_kernel_containment a d hd)) ^ k :=
  Submodule.mapQ_pow _ (commutingFamilyEnd_kernel_containment a d hd) k

end MathlibExt.RelationKernelLattice
