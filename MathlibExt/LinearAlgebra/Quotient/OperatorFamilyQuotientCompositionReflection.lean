/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyQuotientInjectivityObstruction

/-!
# Composed quotient-layer obstruction and original preimage reflection

For original simultaneous-kernel quotients and two actual coefficient maps,
the kernel of the native quotient composite is exactly the original classes
whose actual composite representative lies in the final common kernel.
Individual preimage equalities compose to this equality. Conversely an
injective final quotient composite reflects the first native quotient map.
No quotient factory, expected injectivity or coefficient flatness is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.RelationKernelLattice

universe uR vM vN vP uJ uK uL

variable {R : Type uR} [Ring R]
  {M : Type vM} [AddCommGroup M] [Module R M]
  {N : Type vN} [AddCommGroup N] [Module R N]
  {P : Type vP} [AddCommGroup P] [Module R P]
  {J : Type uJ} {K : Type uK} {L : Type uL}

/-- **The composed original quotient-zero obstruction is the final kernel preimage.**
For a,b,c,u,v and actual containments hs,ht, the quotient composite applied
to original [x] is zero iff v(u x) lies in ⋂ker c. This is the native
representative formula and needs no injectivity, surjectivity or expected exactness.

Source: derived here.
-/
theorem containedFamilyNativeQuotientMap_comp_mk_zero_iff
    (a : J → Module.End R M) (b : K → Module.End R N) (c : L → Module.End R P)
    (u : M →ₗ[R] N) (v : N →ₗ[R] P)
    (hs : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u)
    (ht : (⨅ k, (b k).ker) ≤ (⨅ l, (c l).ker).comap v) (x : M) :
    (Submodule.mapQ (⨅ k, (b k).ker) (⨅ l, (c l).ker) v ht)
        (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs
          (Submodule.Quotient.mk x)) = 0 ↔
      v (u x) ∈ (⨅ l, (c l).ker) :=
  Submodule.Quotient.eq_zero_iff_mem

/-- **Actual individual common-kernel preimage equalities compose.**
For a,b,c,u,v with u⁻¹(⋂ker b)=⋂ker a and v⁻¹(⋂ker c)=⋂ker b,
the actual composite satisfies (vu)⁻¹(⋂ker c)=⋂ker a. Native comap_comp
proves this with the original kernels and coefficient maps unchanged.

Source: derived here.
-/
theorem simultaneousKernel_preimage_comp_eq
    (a : J → Module.End R M) (b : K → Module.End R N) (c : L → Module.End R P)
    (u : M →ₗ[R] N) (v : N →ₗ[R] P)
    (hu : (⨅ k, (b k).ker).comap u = (⨅ j, (a j).ker))
    (hv : (⨅ l, (c l).ker).comap v = (⨅ k, (b k).ker)) :
    (⨅ l, (c l).ker).comap (v.comp u) = (⨅ j, (a j).ker) := by
  rw [Submodule.comap_comp, hv, hu]

/-- **Individual original quotient injectivity gives actual composite quotient injectivity.**
For a,b,c,u,v and actual containments, if each native mapQ is injective,
then their actual composite is injective. This is composition of the same
original quotient maps, with no newly constructed quotient comparison or flatness hypothesis.

Source: derived here.
-/
theorem containedFamilyNativeQuotientMap_comp_injective
    (a : J → Module.End R M) (b : K → Module.End R N) (c : L → Module.End R P)
    (u : M →ₗ[R] N) (v : N →ₗ[R] P)
    (hs : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u)
    (ht : (⨅ k, (b k).ker) ≤ (⨅ l, (c l).ker).comap v)
    (hu : Function.Injective
      (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs))
    (hv : Function.Injective
      (Submodule.mapQ (⨅ k, (b k).ker) (⨅ l, (c l).ker) v ht)) :
    Function.Injective ((Submodule.mapQ (⨅ k, (b k).ker) (⨅ l, (c l).ker) v ht).comp
      (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs)) :=
  hv.comp hu

/-- **An injective actual quotient composite reflects injectivity of the original first map.**
For the same native quotient maps, injectivity of mapQ(v)∘mapQ(u) forces
mapQ(u) injective. This is actual function cancellation on the original
quotients, without assuming v injective on its ambient module or quotient.

Source: derived here.
-/
theorem containedFamilyNativeQuotientMap_first_injective_of_comp
    (a : J → Module.End R M) (b : K → Module.End R N) (c : L → Module.End R P)
    (u : M →ₗ[R] N) (v : N →ₗ[R] P)
    (hs : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u)
    (ht : (⨅ k, (b k).ker) ≤ (⨅ l, (c l).ker).comap v)
    (h : Function.Injective
      ((Submodule.mapQ (⨅ k, (b k).ker) (⨅ l, (c l).ker) v ht).comp
        (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs))) :
    Function.Injective (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs) := by
  intro x y hxy
  apply h
  exact congrArg (Submodule.mapQ (⨅ k, (b k).ker) (⨅ l, (c l).ker) v ht) hxy

/-- **Surjectivity of the actual quotient composite reflects surjectivity of the final map.**
For a,b,c,u,v and actual containments, every final quotient class in the
image of the composite lies in mapQ(v)'s image. Hence actual composite
surjectivity makes the final native quotient map surjective, preserving original representatives.

Source: derived here.
-/
theorem containedFamilyNativeQuotientMap_last_surjective_of_comp
    (a : J → Module.End R M) (b : K → Module.End R N) (c : L → Module.End R P)
    (u : M →ₗ[R] N) (v : N →ₗ[R] P)
    (hs : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u)
    (ht : (⨅ k, (b k).ker) ≤ (⨅ l, (c l).ker).comap v)
    (h : Function.Surjective
      ((Submodule.mapQ (⨅ k, (b k).ker) (⨅ l, (c l).ker) v ht).comp
        (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs))) :
    Function.Surjective (Submodule.mapQ (⨅ k, (b k).ker) (⨅ l, (c l).ker) v ht) := by
  intro z
  obtain ⟨x, hx⟩ := h z
  exact ⟨Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs x, hx⟩

end MathlibExt.RelationKernelLattice
