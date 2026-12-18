/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyKernelContainment

/-!
# Semilinear coefficient-ring maps on actual simultaneous-kernel quotient layers

For rings R,S, an actual χ:R→S-semilinear coefficient map and operator-family
intertwining squares preserve the original common-kernel equations. Native
semilinear Submodule.mapQ then descends the same coefficient map. Composition
retains the actual scalar-ring map through RingHomCompTriple, and zero criteria
use the necessary original kernel containment. No flatness or arbitrary exact
coefficient functor is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.RelationKernelLattice

universe uR uS uT vM vN vP uJ uK uL

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {T : Type uT} [Ring T]
  {M : Type vM} [AddCommGroup M] [Module R M]
  {N : Type vN} [AddCommGroup N] [Module S N]
  {P : Type vP} [AddCommGroup P] [Module T P]
  {J : Type uJ} {K : Type uK} {L : Type uL}
  {χ : R →+* S} {ψ : S →+* T} {ω : R →+* T}

/-- **An actual semilinear family intertwiner preserves the original simultaneous kernels.**
For a:J→End_R M,b:K→End_S N,r:K→J and χ-semilinear u:M→N,
assume the actual pointwise square u(a_{r(k)}x)=b_k(u x). Original zero
operator equations then map to zero in every target operator, even when χ
or r is not injective or surjective and either family is empty or infinite.

Source: derived here.
-/
theorem semilinearFamilyIntertwiner_kernel_containment
    (a : J → Module.End R M) (b : K → Module.End S N) (r : K → J)
    (u : M →ₛₗ[χ] N) (h : ∀ k x, u ((a (r k)) x) = (b k) (u x)) :
    (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u := by
  intro x hx
  rw [Submodule.mem_iInf] at hx ⊢
  intro k
  change (b k) (u x) = 0
  rw [← h k x]
  have hz : (a (r k)) x = 0 := hx (r k)
  rw [hz, map_zero]

/-- **The native semilinear quotient map retains the original coefficient representative.**
For actual χ,u,a,b,r,h, use mapQ with the earned common-kernel containment.
It maps the original class [x] to [u x] in the target S-module quotient,
retaining its actual χ-semilinear scalar law and original kernel relations.

Source: derived here.
-/
theorem semilinearFamilyNativeQuotientMap_mk
    (a : J → Module.End R M) (b : K → Module.End S N) (r : K → J)
    (u : M →ₛₗ[χ] N) (h : ∀ k x, u ((a (r k)) x) = (b k) (u x)) (x : M) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u
        (semilinearFamilyIntertwiner_kernel_containment a b r u h)
        (Submodule.Quotient.mk x) = Submodule.Quotient.mk (u x) := rfl

/-- **Actual semilinear coefficient composition preserves the original family square.**
For χ-semilinear u and ψ-semilinear v, selectors r,s and actual hᵤ,hᵥ,
the composite v(u x) satisfies the original c-family square with r∘s.
The pointwise formula keeps the scalar maps ordered χ then ψ and needs no
commutativity or semilinear isomorphism assumption.

Source: derived here.
-/
theorem semilinearFamilyIntertwiner_comp_square [RingHomCompTriple χ ψ ω]
    (a : J → Module.End R M) (b : K → Module.End S N) (c : L → Module.End T P)
    (r : K → J) (s : L → K) (u : M →ₛₗ[χ] N) (v : N →ₛₗ[ψ] P)
    (hu : ∀ k x, u ((a (r k)) x) = (b k) (u x))
    (hv : ∀ l y, v ((b (s l)) y) = (c l) (v y)) (l : L) (x : M) :
    (v.comp u) ((a (r (s l))) x) = (c l) ((v.comp u) x) := by
  change v (u ((a (r (s l))) x)) = (c l) (v (u x))
  rw [hu (s l) x, hv l (u x)]

/-- **Native quotient maps respect actual semilinear coefficient-ring composition.**
With RingHomCompTriple χ ψ ω, the quotient map for v∘u and the earned
composite family containment equals mapQ(v)∘mapQ(u). Original quotient
representatives, source/target scalar rings and kernel conditions remain explicit.
No tensor exactness or expected comparison is used.

Source: derived here.
-/
theorem semilinearFamilyNativeQuotientMap_comp [RingHomCompTriple χ ψ ω]
    (a : J → Module.End R M) (b : K → Module.End S N) (c : L → Module.End T P)
    (r : K → J) (s : L → K) (u : M →ₛₗ[χ] N) (v : N →ₛₗ[ψ] P)
    (hu : ∀ k x, u ((a (r k)) x) = (b k) (u x))
    (hv : ∀ l y, v ((b (s l)) y) = (c l) (v y)) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ l, (c l).ker) (v.comp u)
        (semilinearFamilyIntertwiner_kernel_containment a c (r ∘ s) (v.comp u)
          (semilinearFamilyIntertwiner_comp_square a b c r s u v hu hv)) =
      (Submodule.mapQ (⨅ k, (b k).ker) (⨅ l, (c l).ker) v
        (semilinearFamilyIntertwiner_kernel_containment b c s v hv)).comp
      (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u
        (semilinearFamilyIntertwiner_kernel_containment a b r u hu)) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (⨅ j, (a j).ker).mkQ_surjective q
  rfl

/-- **The actual semilinear quotient-zero obstruction is target common-kernel membership.**
For χ,u,a,b,r,h and original x:M, native mapQ([x])=0 iff u x belongs
to ⋂ker b. This retains the source R-module quotient and target S-module
quotient and needs no surjectivity of χ, r, or u.

Source: derived here.
-/
theorem semilinearFamilyNativeQuotientMap_mk_zero_iff
    (a : J → Module.End R M) (b : K → Module.End S N) (r : K → J)
    (u : M →ₛₗ[χ] N) (h : ∀ k x, u ((a (r k)) x) = (b k) (u x)) (x : M) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u
        (semilinearFamilyIntertwiner_kernel_containment a b r u h)
        (Submodule.Quotient.mk x) = 0 ↔ u x ∈ (⨅ k, (b k).ker) :=
  Submodule.Quotient.eq_zero_iff_mem

end MathlibExt.RelationKernelLattice
