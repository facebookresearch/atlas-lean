/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularGroupHom
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularHomH0Naturality

/-!
# **Actual regular-Hom restriction along arbitrary group homomorphisms**

For \(f:G\to H\), the original regular group map \(\Lambda_f:k[G]\to\operatorname{Res}_f k[H]\)
gives precomposition
\(\operatorname{Res}_f\operatorname{Hom}_k(k[H],A)\to
\operatorname{Hom}_k(k[G],\operatorname{Res}_f A)\).
It intertwines the given actions, and it commutes with every coefficient morphism.
Its identity-basis reader agrees with the original reader over \(H\).

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace groupCohomology

universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]

/-- **The actual regular-Hom group restriction is original precomposition.**
For \(f:G\to H\), it sends \(\ell:k[H]\to A\) to \(\ell\Lambda_f:k[G]\to A\),
with the original restricted coefficient action.

Source: derived here. -/
def regularHomGroupRestriction (f : G →* H) (A : Rep.{u} k H) :
    Rep.res f ((Rep.ihom (Rep.leftRegular k H)).obj A) ⟶
      (Rep.ihom (Rep.leftRegular k G)).obj (Rep.res f A) :=
  Rep.ofHom
    { toFun ℓ := ℓ.comp (regularGroupHom (k := k) f).hom.toLinearMap
      map_add' ℓ m := rfl
      map_smul' a ℓ := rfl
      isIntertwining' g := by
        apply LinearMap.ext
        intro ℓ
        apply LinearMap.ext
        intro x
        change A.ρ (f g) (ℓ ((Rep.leftRegular k H).ρ (f g)⁻¹
            ((regularGroupHom (k := k) f).hom x))) =
          A.ρ (f g) (ℓ ((regularGroupHom (k := k) f).hom
            ((Rep.leftRegular k G).ρ g⁻¹ x)))
        have h := Rep.hom_comm_apply (regularGroupHom (k := k) f) g⁻¹ x
        change (regularGroupHom (k := k) f).hom ((Rep.leftRegular k G).ρ g⁻¹ x) =
          (Rep.leftRegular k H).ρ (f g⁻¹) ((regularGroupHom (k := k) f).hom x) at h
        rw [map_inv] at h
        exact congrArg (fun y => A.ρ (f g) (ℓ y)) h.symm }

/-- **The actual regular-Hom group restriction has its original linear reader.**
For \(x\in k[G]\), the coefficient value is \(\ell(\Lambda_f x)\).

Source: derived here. -/
theorem regularHomGroupRestriction_apply (f : G →* H) (A : Rep.{u} k H)
    (ℓ : Rep.res f ((Rep.ihom (Rep.leftRegular k H)).obj A)) (x : Rep.leftRegular k G) :
    (regularHomGroupRestriction f A).hom ℓ x = ℓ ((regularGroupHom (k := k) f).hom x) := rfl

/-- **The actual regular-Hom group restriction reads the original group generators.**
For \(g\in G\), the value at \([g]\) is the original \(\ell([f(g)])\).

Source: derived here. -/
theorem regularHomGroupRestriction_single (f : G →* H) (A : Rep.{u} k H)
    (ℓ : Rep.res f ((Rep.ihom (Rep.leftRegular k H)).obj A)) (g : G) :
    (regularHomGroupRestriction f A).hom ℓ (MonoidAlgebra.single g (1 : k)) =
      ℓ (MonoidAlgebra.single (f g) (1 : k)) := by
  rw [regularHomGroupRestriction_apply, regularGroupHom_single]

/-- **Actual group restriction commutes with arbitrary coefficient morphisms.**
For \(a:A\to B\), the original square is postcomposition by \(a\) and precomposition by
\(\Lambda_f\), with the same restricted actions on both sides.

Source: derived here. -/
@[reassoc]
theorem regularHomGroupRestriction_naturality (f : G →* H) {A B : Rep.{u} k H} (a : A ⟶ B) :
    (Rep.resFunctor f).map ((Rep.ihom (Rep.leftRegular k H)).map a) ≫
        regularHomGroupRestriction f B = regularHomGroupRestriction f A ≫
      (Rep.ihom (Rep.leftRegular k G)).map ((Rep.resFunctor f).map a) := by
  ext ℓ x
  rfl

/-- **The original degree-zero group map preserves the actual regular-Hom reader.**
For \(f:G\to H\), the native group/coefficient map followed by the \(G\)-reader equals
the original \(H\)-reader on the same underlying coefficient module \(A\).

Source: derived here. -/
@[reassoc]
theorem regularHomGroupRestriction_H0_reader (f : G →* H) (A : Rep.{u} k H) :
    map f (regularHomGroupRestriction f A) 0 ≫ (regularHomH0Iso (Rep.res f A)).hom =
      (regularHomH0Iso A).hom := by
  ext z
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, regularHomH0Iso_hom_apply,
    regularHomH0Iso_hom_apply]
  have h := congrArg (fun m => m z)
    (map_H0Iso_hom_f f (regularHomGroupRestriction f A))
  have he := congrArg (fun ℓ : Rep.leftRegular k G →ₗ[k] A =>
    ℓ (MonoidAlgebra.single (1 : G) (1 : k))) h
  simpa only [regularHomGroupRestriction_apply, regularGroupHom_single, map_one] using he

end groupCohomology
