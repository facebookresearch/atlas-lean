/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyKernelContainment

/-!
# Native quotient-layer composition for actual operator-family maps

The family intertwining squares earn the exact simultaneous-kernel containment
needed by native Submodule.mapQ. This file proves identity, composition and
representative zero criteria directly for that native map; it introduces no
parallel quotient-map definition. Families may have different, empty or infinite
indices and R may be noncommutative.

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

/-- **The actual native family quotient map keeps the original representative.**
For a,b,r,u,h, use mapQ with the earned familyIntertwiner_kernel_containment.
The original class of x modulo ⋂ker a maps to the class of u x modulo ⋂ker b.
This is the native quotient-map characteristic, with no new quotient factory.

Source: derived here.
-/
theorem familyNativeQuotientMap_mk
    (a : J → Module.End R M) (b : K → Module.End R N) (r : K → J)
    (u : M →ₗ[R] N) (h : ∀ k, u.comp (a (r k)) = (b k).comp u) (x : M) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u
        (familyIntertwiner_kernel_containment a b r u h) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (u x) := rfl

/-- **The native quotient map of actual composite family intertwiners is the composite map.**
For a,b,c,r,s,u,v,hu,hv, the native mapQ of v∘u with its earned composite
containment equals mapQ(v)∘mapQ(u). The source and target are the actual
simultaneous-kernel quotients, and each original containment is structurally earned.

Source: derived here.
-/
theorem familyNativeQuotientMap_comp
    (a : J → Module.End R M) (b : K → Module.End R N) (c : L → Module.End R P)
    (r : K → J) (s : L → K) (u : M →ₗ[R] N) (v : N →ₗ[R] P)
    (hu : ∀ k, u.comp (a (r k)) = (b k).comp u)
    (hv : ∀ l, v.comp (b (s l)) = (c l).comp v) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ l, (c l).ker) (v.comp u)
        (familyIntertwiner_comp_kernel_containment a b c r s u v hu hv) =
      (Submodule.mapQ (⨅ k, (b k).ker) (⨅ l, (c l).ker) v
        (familyIntertwiner_kernel_containment b c s v hv)).comp
      (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u
        (familyIntertwiner_kernel_containment a b r u hu)) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (⨅ j, (a j).ker).mkQ_surjective q
  rfl

/-- **The actual identity family map is the native identity on the original quotient layer.**
For a:J→End M and identity selector/map, mapQ with the earned identity
containment is the identity on M/⋂ker a. The family may be empty or infinite;
no nonempty-index or expected identity comparison is supplied.

Source: derived here.
-/
theorem familyNativeQuotientMap_id (a : J → Module.End R M) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ j, (a j).ker) LinearMap.id
        (familyIntertwiner_kernel_containment a a id LinearMap.id
          (familyIntertwiner_id_square a)) = LinearMap.id := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (⨅ j, (a j).ker).mkQ_surjective q
  rfl

/-- **Zero of the mapped original quotient class is exactly the actual target kernel condition.**
For a,b,r,u,h and original x:M, its native quotient image is zero iff
u x∈⋂ker b. The source is the original class [x], and no injectivity or
surjectivity of u is needed. This is the precise zero obstruction at the target layer.

Source: derived here.
-/
theorem familyNativeQuotientMap_mk_eq_zero_iff
    (a : J → Module.End R M) (b : K → Module.End R N) (r : K → J)
    (u : M →ₗ[R] N) (h : ∀ k, u.comp (a (r k)) = (b k).comp u) (x : M) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u
        (familyIntertwiner_kernel_containment a b r u h) (Submodule.Quotient.mk x) = 0 ↔
      u x ∈ (⨅ k, (b k).ker) :=
  Submodule.Quotient.eq_zero_iff_mem

/-- **Actual injective family intertwiners with surjective selector reflect original zero classes.**
For a,b,r,u,h with u injective and r surjective, the native quotient image of
[x] is zero iff x∈⋂ker a, equivalently [x]=0. Both reflection hypotheses
are structural and required to recover every original source operator equation.

Source: derived here.
-/
theorem familyNativeQuotientMap_reflects_mk_zero
    (a : J → Module.End R M) (b : K → Module.End R N) (r : K → J)
    (u : M →ₗ[R] N) (h : ∀ k, u.comp (a (r k)) = (b k).comp u)
    (hr : Function.Surjective r) (hu : Function.Injective u) (x : M) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u
        (familyIntertwiner_kernel_containment a b r u h) (Submodule.Quotient.mk x) = 0 ↔
      (Submodule.Quotient.mk x : M ⧸ (⨅ j, (a j).ker)) = 0 := by
  rw [familyNativeQuotientMap_mk_eq_zero_iff,
    familyIntertwiner_mem_simultaneousKernel_iff a b r u h hr hu,
    Submodule.Quotient.eq_zero_iff_mem]

/-- **Native quotient-layer maps do not depend on the proof of actual kernel containment.**
For a,b and u, any two proofs hs,ht of ⋂ker a≤u⁻¹(⋂ker b) produce
identical native mapQ maps. Their original representatives both map by u;
this removes proof-transport boilerplate without weakening the necessary containment.

Source: derived here.
-/
theorem familyNativeQuotientMap_containment_proof_independent
    (a : J → Module.End R M) (b : K → Module.End R N) (u : M →ₗ[R] N)
    (hs ht : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hs =
      Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u ht := rfl

end MathlibExt.RelationKernelLattice
