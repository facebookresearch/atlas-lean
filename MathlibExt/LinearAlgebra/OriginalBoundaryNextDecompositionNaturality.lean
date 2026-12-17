/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Boundary-plus-next-step decompositions and actual coefficient isomorphisms

All original cycle modules, boundary submodules, next-step submodules and leading
quotient maps are explicit linear data. A coefficient isomorphism commuting with
the actual leading maps and carrying the supplied submodules in both directions
transports the concrete boundary decomposition. Native quotient maps give the
resulting naturality square. No desired kernel equality or graded isomorphism is
assumed as an outcome map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Submodule

universe uR u v w t

variable {R : Type uR} [Ring R]
    {Z : Type u} [AddCommGroup Z] [Module R Z]
    {Z' : Type v} [AddCommGroup Z'] [Module R Z']
    {E : Type w} [AddCommGroup E] [Module R E]
    {E' : Type t} [AddCommGroup E'] [Module R E']
    (p : Z →ₗ[R] E) (p' : Z' →ₗ[R] E')
    (D T : Submodule R Z) (D' T' : Submodule R Z')
    (B : Submodule R E) (B' : Submodule R E')

/-- **Original boundary-plus-next-step representative condition.**

Every actual \(z\) with \(p(z)\in B\) is a sum of an original boundary
\(d\in D\) and an original next-step cycle \(t\in T\).

Source: derived here.
-/
def HasOriginalBoundaryNextDecomposition : Prop :=
  ∀ z : Z, p z ∈ B → ∃ d ∈ D, ∃ t ∈ T, z = d + t

/-- **Actual coefficient isomorphisms transport boundary decomposition.**

For actual \(e:Z\simeq Z'\), \(a:E\simeq E'\), assume
\(a(pz)=p'(ez)\), that \(a^{-1}(B')\subseteq B\), and that
\(e(D)\subseteq D'\), \(e(T)\subseteq T'\). The original source
representative condition then gives the target representative condition.

Source: derived here.
-/
theorem originalBoundaryNextDecomposition_of_equiv
    (e : Z ≃ₗ[R] Z') (a : E ≃ₗ[R] E')
    (hp : ∀ z, a (p z) = p' (e z))
    (hB : ∀ y ∈ B', a.symm y ∈ B)
    (hD : ∀ d ∈ D, e d ∈ D') (hT : ∀ t ∈ T, e t ∈ T')
    (hd : HasOriginalBoundaryNextDecomposition p D T B) :
    HasOriginalBoundaryNextDecomposition p' D' T' B' := by
  intro z hz
  have hpz : p (e.symm z) = a.symm (p' z) := by
    apply a.injective
    rw [hp, e.apply_symm_apply, a.apply_symm_apply]
  obtain ⟨d, hdD, t, htT, hdt⟩ := hd (e.symm z) (by rw [hpz]; exact hB _ hz)
  refine ⟨e d, hD d hdD, e t, hT t htT, ?_⟩
  have he := congrArg e hdt
  simpa only [e.apply_symm_apply, map_add] using he

/-- **Original boundary and next-step submodules map into the actual target sum.**

For an actual coefficient map \(f:Z\to Z'\) carrying \(D\) into \(D'\)
and \(T\) into \(T'\), the same map carries \(D+T\) into \(D'+T'\).

Source: derived here.
-/
theorem originalBoundaryNext_map_le (f : Z →ₗ[R] Z')
    (hD : D ≤ D'.comap f) (hT : T ≤ T'.comap f) :
    D ⊔ T ≤ (D' ⊔ T').comap f := by
  apply sup_le
  · exact hD.trans (comap_mono le_sup_left)
  · exact hT.trans (comap_mono le_sup_right)

/-- **Actual coefficient map of original boundary-next quotients.**

The supplied actual map \(f\) induces the native quotient map
\(Z/(D+T)\to Z'/(D'+T')\), with its original representative values.

Source: derived here.
-/
def originalBoundaryNextQuotientMap (f : Z →ₗ[R] Z')
    (hD : D ≤ D'.comap f) (hT : T ≤ T'.comap f) :
    Z ⧸ (D ⊔ T) →ₗ[R] Z' ⧸ (D' ⊔ T') :=
  Submodule.mapQ (D ⊔ T) (D' ⊔ T') f (originalBoundaryNext_map_le D T D' T' f hD hT)

/-- **Original quotient map retains actual coefficient representatives.**

The native map sends \([z]\) to \([f(z)]\) in the actual target quotient.

Source: derived here.
-/
@[simp]
theorem originalBoundaryNextQuotientMap_mk (f : Z →ₗ[R] Z')
    (hD : D ≤ D'.comap f) (hT : T ≤ T'.comap f) (z : Z) :
    originalBoundaryNextQuotientMap D T D' T' f hD hT (Quotient.mk z) =
      Quotient.mk (f z) := rfl

/-- **Original leading quotient maps are coefficient-natural.**

For actual \(f:Z\to Z'\), \(a:E\to E'\) with \(a(pz)=p'(fz)\),
assume \(D+T\subseteq p^{-1}B\), \(D'+T'\subseteq p'^{-1}B'\),
and \(a(B)\subseteq B'\). The induced maps of original quotients form
an actual commuting square, with no expected graded isomorphism premise.

Source: derived here.
-/
theorem originalLeadingQuotient_naturality
    (f : Z →ₗ[R] Z') (a : E →ₗ[R] E')
    (hp : ∀ z, a (p z) = p' (f z))
    (hD : D ≤ D'.comap f) (hT : T ≤ T'.comap f)
    (hB : B ≤ B'.comap a)
    (hpD : D ⊔ T ≤ B.comap p) (hpD' : D' ⊔ T' ≤ B'.comap p') :
    (Submodule.mapQ B B' a hB).comp (Submodule.mapQ (D ⊔ T) B p hpD) =
      (Submodule.mapQ (D' ⊔ T') B' p' hpD').comp
        (originalBoundaryNextQuotientMap D T D' T' f hD hT) := by
  ext z
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective z
  exact congrArg Submodule.Quotient.mk (hp z)

end Submodule
