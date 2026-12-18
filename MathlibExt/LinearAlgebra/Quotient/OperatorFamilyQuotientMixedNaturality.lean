/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyNativeQuotientComposition

/-!
# Actual mixed-map naturality on simultaneous-kernel quotient layers

Four actual coefficient maps with the necessary original kernel containments
form a commuting ambient square. Native mapQ sends that same square to the
quotient layers. The proof is on original representatives, and family selectors
are needed only to earn their particular containments. This covers mixed
operator-family choices without an assumed quotient square or extra exactness.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.RelationKernelLattice

universe uR vM vN vP vQ uJ uK uL uH

variable {R : Type uR} [Ring R]
  {M : Type vM} [AddCommGroup M] [Module R M]
  {N : Type vN} [AddCommGroup N] [Module R N]
  {P : Type vP} [AddCommGroup P] [Module R P]
  {Q : Type vQ} [AddCommGroup Q] [Module R Q]
  {J : Type uJ} {K : Type uK} {L : Type uL} {H : Type uH}

/-- **A genuine ambient coefficient square induces the native quotient-layer square.**
For a,b,c,d actual operator families, maps u:M→N,v:P→Q,p:M→P,q:N→Q
with q∘u=v∘p and the four necessary simultaneous-kernel containments,
native mapQ(q)∘mapQ(u)=mapQ(v)∘mapQ(p). No family-index identification,
quotient square, injectivity or exactness of the maps is supplied.

Source: derived here.
-/
theorem containedFamilyNativeQuotientMap_square
    (a : J → Module.End R M) (b : K → Module.End R N)
    (c : L → Module.End R P) (d : H → Module.End R Q)
    (u : M →ₗ[R] N) (v : P →ₗ[R] Q) (p : M →ₗ[R] P) (q : N →ₗ[R] Q)
    (hu : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u)
    (hv : (⨅ l, (c l).ker) ≤ (⨅ h, (d h).ker).comap v)
    (hp : (⨅ j, (a j).ker) ≤ (⨅ l, (c l).ker).comap p)
    (hq : (⨅ k, (b k).ker) ≤ (⨅ h, (d h).ker).comap q)
    (hw : q.comp u = v.comp p) :
    (Submodule.mapQ (⨅ k, (b k).ker) (⨅ h, (d h).ker) q hq).comp
        (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hu) =
      (Submodule.mapQ (⨅ l, (c l).ker) (⨅ h, (d h).ker) v hv).comp
        (Submodule.mapQ (⨅ j, (a j).ker) (⨅ l, (c l).ker) p hp) := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (⨅ j, (a j).ker).mkQ_surjective z
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun hw x)

/-- **Actual mixed family intertwiners earn the quotient square without repeated containments.**
For actual family selectors r,s,t,w and four intertwining coefficient maps,
each needed kernel containment follows from its own original operator square.
Their ambient commutation gives the same native quotient-layer square;
no compatibility of selectors beyond their own actual equations is assumed.

Source: derived here.
-/
theorem familyNativeQuotientMap_mixed_square
    (a : J → Module.End R M) (b : K → Module.End R N)
    (c : L → Module.End R P) (d : H → Module.End R Q)
    (r : K → J) (s : H → L) (t : L → J) (w : H → K)
    (u : M →ₗ[R] N) (v : P →ₗ[R] Q) (p : M →ₗ[R] P) (q : N →ₗ[R] Q)
    (hu : ∀ k, u.comp (a (r k)) = (b k).comp u)
    (hv : ∀ h, v.comp (c (s h)) = (d h).comp v)
    (hp : ∀ l, p.comp (a (t l)) = (c l).comp p)
    (hq : ∀ h, q.comp (b (w h)) = (d h).comp q)
    (hw : q.comp u = v.comp p) :
    (Submodule.mapQ (⨅ k, (b k).ker) (⨅ h, (d h).ker) q
      (familyIntertwiner_kernel_containment b d w q hq)).comp
      (Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u
        (familyIntertwiner_kernel_containment a b r u hu)) =
      (Submodule.mapQ (⨅ l, (c l).ker) (⨅ h, (d h).ker) v
        (familyIntertwiner_kernel_containment c d s v hv)).comp
        (Submodule.mapQ (⨅ j, (a j).ker) (⨅ l, (c l).ker) p
          (familyIntertwiner_kernel_containment a c t p hp)) :=
  containedFamilyNativeQuotientMap_square a b c d u v p q
    (familyIntertwiner_kernel_containment a b r u hu)
    (familyIntertwiner_kernel_containment c d s v hv)
    (familyIntertwiner_kernel_containment a c t p hp)
    (familyIntertwiner_kernel_containment b d w q hq) hw

/-- **Equal actual ambient coefficient maps give identical native quotient-layer maps.**
For a,b and u,v with their necessary actual kernel containments, u=v implies
mapQ(u)=mapQ(v). The conclusion is equality on the same original quotient
layers and is independent of the particular containment proofs, removing transport boilerplate.

Source: derived here.
-/
theorem containedFamilyNativeQuotientMap_congr
    (a : J → Module.End R M) (b : K → Module.End R N) (u v : M →ₗ[R] N)
    (hu : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap u)
    (hv : (⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap v) (h : u = v) :
    Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) u hu =
      Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) v hv := by
  subst h
  rfl

end MathlibExt.RelationKernelLattice
