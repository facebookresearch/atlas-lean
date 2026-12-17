/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularHomGroupRestriction
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularHomCohomologyComputation

/-!
# **Original regular-Hom cochains compare along every group homomorphism**

For arbitrary \(f:G\to H\), original precomposition by \(\Lambda_f\) induces
\(C^\bullet(H,\operatorname{Hom}_k(k[H],A))\to
C^\bullet(G,\operatorname{Hom}_k(k[G],\operatorname{Res}_f A))\).
Its degree-zero map is the identity under the actual regular-Hom coefficient readers;
both positive-degree objects are the earned original zero objects. The map is therefore
a quasi-isomorphism for every group homomorphism. Identity and composition use the
original regular group maps and native cochain maps, not an input comparison Iso.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits

namespace groupCohomology

universe u
variable {k G H J : Type u} [CommRing k] [Group G] [Group H] [Group J]

/-- **The original degree-zero regular-Hom group comparison is invertible.**
For every \(f:G\to H\), its actual map is the composite of the original coefficient reader
over \(H\) with the inverse original coefficient reader over \(G\).

Source: derived here. -/
theorem regularHomGroupRestriction_map_zero_isIso (f : G →* H) (A : Rep.{u} k H) :
    IsIso (map f (regularHomGroupRestriction f A) 0) := by
  have he : map f (regularHomGroupRestriction f A) 0 =
      (regularHomH0Iso A).hom ≫ (regularHomH0Iso (Rep.res f A)).inv := by
    apply (cancel_mono (regularHomH0Iso (Rep.res f A)).hom).1
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      regularHomGroupRestriction_H0_reader f A
  rw [he]
  infer_instance

/-- **Every positive-degree original regular-Hom group comparison is invertible.**
For \(f:G\to H\), its actual degree-\(n+1\) map is between the earned zero objects.

Source: derived here. -/
theorem regularHomGroupRestriction_map_succ_isIso (f : G →* H) (A : Rep.{u} k H) (n : ℕ) :
    IsIso (map f (regularHomGroupRestriction f A) (n + 1)) :=
  (regularHomCohomology_isZero_succ A n).isIso
    (regularHomCohomology_isZero_succ (Rep.res f A) n) _

/-- **The actual regular-Hom group comparison is a cochain quasi-isomorphism.**
For every \(f:G\to H\), the original map \(C^\bullet(H,\operatorname{Hom}(k[H],A))\to
C^\bullet(G,\operatorname{Hom}(k[G],\operatorname{Res}_f A))\) is a quasi-isomorphism.

Source: derived here. -/
theorem regularHomGroupRestriction_cochains_quasiIso (f : G →* H) (A : Rep.{u} k H) :
    HomologicalComplex.QuasiIso (cochainsMap f (regularHomGroupRestriction f A)) := by
  rw [HomologicalComplex.quasiIso_iff]
  intro n
  rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap]
  cases n with
  | zero => exact regularHomGroupRestriction_map_zero_isIso f A
  | succ n => exact regularHomGroupRestriction_map_succ_isIso f A n

/-- **The original regular-Hom group restriction preserves identity.**
For \(1_G\), the actual restriction coefficient map is the identity of \(\operatorname{Hom}(k[G],A)\).

Source: derived here. -/
theorem regularHomGroupRestriction_id (A : Rep.{u} k G) :
    regularHomGroupRestriction (MonoidHom.id G) A = 𝟙 _ := by
  ext ℓ x
  simp [regularHomGroupRestriction_apply, regularGroupHom_id]

/-- **The original regular-Hom group restriction preserves composition.**
For \(g:G\to H\) and \(f:H\to J\), original precomposition by \(\Lambda_{fg}\)
equals the two original precompositions by \(\Lambda_f\) and \(\Lambda_g\).

Source: derived here. -/
theorem regularHomGroupRestriction_comp (f : H →* J) (g : G →* H) (A : Rep.{u} k J) :
    regularHomGroupRestriction (f.comp g) A =
      (Rep.resFunctor g).map (regularHomGroupRestriction f A) ≫
        regularHomGroupRestriction g (Rep.res f A) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro ℓ
  apply LinearMap.ext
  intro x
  change ℓ ((regularGroupHom (k := k) (f.comp g)).hom x) =
    ℓ ((regularGroupHom (k := k) f).hom ((regularGroupHom (k := k) g).hom x))
  rw [regularGroupHom_comp]
  rfl

/-- **The actual regular-Hom cochain comparison preserves identity.**
The native cochain map for \(1_G\) is the identity of the original regular-Hom cochain complex.

Source: derived here. -/
theorem regularHomGroupRestriction_cochains_id (A : Rep.{u} k G) :
    cochainsMap (MonoidHom.id G) (regularHomGroupRestriction (MonoidHom.id G) A) =
      𝟙 (inhomogeneousCochains ((Rep.ihom (Rep.leftRegular k G)).obj A)) := by
  rw [regularHomGroupRestriction_id, cochainsMap_id]

/-- **The actual regular-Hom cochain comparison preserves composition.**
For \(g:G\to H\) and \(f:H\to J\), the original comparison along \(fg\)
is the composite of the two original native cochain maps.

Source: derived here. -/
theorem regularHomGroupRestriction_cochains_comp (f : H →* J) (g : G →* H)
    (A : Rep.{u} k J) :
    cochainsMap (f.comp g) (regularHomGroupRestriction (f.comp g) A) =
      cochainsMap f (regularHomGroupRestriction f A) ≫
        cochainsMap g (regularHomGroupRestriction g (Rep.res f A)) := by
  rw [regularHomGroupRestriction_comp, cochainsMap_comp]

end groupCohomology
