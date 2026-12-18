/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.ConjugacySimultaneousKernelLattice
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Actual family intertwiners and simultaneous-kernel quotient containment

Let R be any ring, a:J→End_R M,b:K→End_R N actual operator families,
and u:M→N a linear map. A target-to-source selector r:K→J and actual
squares u a_{r(k)}=b_k u imply the precise kernel containment needed for
native quotient descent. This includes different, empty and infinite families;
no quotient model, invariant-kernel conclusion or bijectivity of u is assumed.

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

/-- **An actual operator-family intertwiner preserves simultaneous kernel equations.**
For a:J→End M,b:K→End N,r:K→J and actual u:M→N with u a_{r(k)}=b_k u,
any x in ⋂ⱼker(aⱼ) maps to ⋂ₖker(bₖ). The proof uses each original
operator square and its actual zero value, with no finiteness or selector surjectivity.

Source: derived here.
-/
theorem familyIntertwiner_mem_simultaneousKernel
    (a : J → Module.End R M) (b : K → Module.End R N) (r : K → J)
    (u : M →ₗ[R] N)
    (h : ∀ k, u.comp (a (r k)) = (b k).comp u)
    (x : M) (hx : x ∈ ⨅ j, (a j).ker) :
    u x ∈ ⨅ k, (b k).ker := by
  rw [Submodule.mem_iInf] at hx ⊢
  intro k
  change (b k) (u x) = 0
  have hk := LinearMap.congr_fun (h k) x
  have hz : (a (r k)) x = 0 := hx (r k)
  simpa only [LinearMap.comp_apply, hz, map_zero] using hk.symm

/-- **The actual family square earns precisely the quotient-descent kernel containment.**
For a,b,r,u,h as above, ⋂ⱼker(aⱼ) is contained in u⁻¹(⋂ₖker(bₖ)).
This is the native containment needed by Submodule.mapQ, derived from actual
operator intertwiners rather than supplied as an expected invariant quotient.

Source: derived here.
-/
theorem familyIntertwiner_kernel_containment
    (a : J → Module.End R M) (b : K → Module.End R N) (r : K → J)
    (u : M →ₗ[R] N)
    (h : ∀ k, u.comp (a (r k)) = (b k).comp u) :
    (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u :=
  familyIntertwiner_mem_simultaneousKernel a b r u h

/-- **Composition of actual family selectors and intertwiners retains its original square.**
For a,b,c,selectors r:K→J,s:L→K and actual maps u:M→N,v:N→P with
u a_{r(k)}=b_k u and v b_{s(l)}=c_l v, the composite satisfies
(vu) a_{r(s(l))}=c_l(vu). The selector and coefficient-map order are explicit.

Source: derived here.
-/
theorem familyIntertwiner_comp_square
    (a : J → Module.End R M) (b : K → Module.End R N) (c : L → Module.End R P)
    (r : K → J) (s : L → K) (u : M →ₗ[R] N) (v : N →ₗ[R] P)
    (hu : ∀ k, u.comp (a (r k)) = (b k).comp u)
    (hv : ∀ l, v.comp (b (s l)) = (c l).comp v) (l : L) :
    (v.comp u).comp (a (r (s l))) = (c l).comp (v.comp u) := by
  apply LinearMap.ext
  intro x
  change v (u ((a (r (s l))) x)) = (c l) (v (u x))
  rw [LinearMap.congr_fun (hu (s l)) x,
    LinearMap.congr_fun (hv l) (u x)]

/-- **The composite family map earns original simultaneous-kernel containment directly.**
For the same a,b,c,r,s,u,v, the actual composed squares preserve the original
common kernel of a inside that of c. The containment uses the original composite
selector r∘s, with no expected quotient-composition hypothesis.

Source: derived here.
-/
theorem familyIntertwiner_comp_kernel_containment
    (a : J → Module.End R M) (b : K → Module.End R N) (c : L → Module.End R P)
    (r : K → J) (s : L → K) (u : M →ₗ[R] N) (v : N →ₗ[R] P)
    (hu : ∀ k, u.comp (a (r k)) = (b k).comp u)
    (hv : ∀ l, v.comp (b (s l)) = (c l).comp v) :
    (⨅ j, (a j).ker) ≤ (⨅ l, (c l).ker).comap (v.comp u) :=
  familyIntertwiner_kernel_containment a c (r ∘ s) (v.comp u)
    (familyIntertwiner_comp_square a b c r s u v hu hv)

/-- **A family-selector identity and ambient identity give the actual original square.**
For a:J→End M, id_M∘aⱼ=aⱼ∘id_M. The same original family is retained,
including an empty J, and the native identity square supplies its kernel containment.

Source: derived here.
-/
theorem familyIntertwiner_id_square (a : J → Module.End R M) (j : J) :
    LinearMap.id.comp (a j) = (a j).comp LinearMap.id := by
  rw [LinearMap.id_comp, LinearMap.comp_id]

/-- **Surjective selection and an injective ambient map reflect simultaneous kernel membership.**
For actual a,b,r,u,h, suppose r is surjective and u injective. Then
u x∈⋂ₖker(bₖ) iff x∈⋂ⱼker(aⱼ): the backward direction is preservation,
and the forward reads each original operator square at a selected preimage.

Source: derived here.
-/
theorem familyIntertwiner_mem_simultaneousKernel_iff
    (a : J → Module.End R M) (b : K → Module.End R N) (r : K → J)
    (u : M →ₗ[R] N)
    (h : ∀ k, u.comp (a (r k)) = (b k).comp u)
    (hr : Function.Surjective r) (hu : Function.Injective u) (x : M) :
    u x ∈ (⨅ k, (b k).ker) ↔ x ∈ (⨅ j, (a j).ker) := by
  constructor
  · intro hx
    rw [Submodule.mem_iInf] at hx ⊢
    intro j
    obtain ⟨k, rfl⟩ := hr j
    change (a (r k)) x = 0
    apply hu
    have hk := LinearMap.congr_fun (h k) x
    have hz : (b k) (u x) = 0 := hx k
    simpa only [LinearMap.comp_apply, hz, map_zero] using hk
  · exact familyIntertwiner_mem_simultaneousKernel a b r u h x

end MathlibExt.RelationKernelLattice
