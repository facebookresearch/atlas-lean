/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularHomH0Iso

/-!
# **Arbitrary coefficient naturality of the original regular-Hom reader**

The actual functor \(A\mapsto H^0(G,\operatorname{Hom}_k(k[G],A))\) uses the original
internal-Hom and group-cohomology maps. Evaluation at \([1]\) gives a natural
isomorphism to the original underlying-module functor. The coefficient square holds
for every representation morphism, including noninvertible ones; the inverse classes
therefore satisfy the same actual naturality.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **The original regular-Hom degree-zero coefficient functor.**
It is the composite \(\operatorname{Hom}_k(k[G],-)\) followed by the existing \(H^0(G,-)\).

Source: derived here. -/
abbrev regularHomH0Functor : Rep.{u} k G ⥤ ModuleCat.{u} k :=
  Rep.ihom (Rep.leftRegular k G) ⋙ functor k G 0

/-- **The actual regular-Hom reader commutes with arbitrary coefficient maps.**
For \(f:A\to B\), the two routes satisfy
\(H^0(\operatorname{Hom}(k[G],f))\gg e_B=e_A\gg f\).

Source: derived here. -/
@[reassoc]
theorem regularHomH0Iso_naturality {A B : Rep.{u} k G} (f : A ⟶ B) :
    (regularHomH0Functor (k := k) (G := G)).map f ≫ (regularHomH0Iso B).hom =
      (regularHomH0Iso A).hom ≫ f.toModuleCatHom := by
  ext z
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, regularHomH0Iso_hom_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, regularHomH0Iso_hom_apply]
  have h := congrArg (fun m => m z)
    (map_id_comp_H0Iso_hom ((Rep.ihom (Rep.leftRegular k G)).map f))
  have he := congrArg (fun v => v.val (MonoidAlgebra.single (1 : G) (1 : k))) h
  exact he

/-- **The original regular-Hom coefficient model is naturally the underlying module.**
The existing pointwise charts give
\(H^0(G,\operatorname{Hom}_k(k[G],-))\cong\mathrm{forget}_k\) for every group \(G\).

Source: derived here. -/
def regularHomH0NatIso : regularHomH0Functor (k := k) (G := G) ≅
    forget₂ (Rep.{u} k G) (ModuleCat.{u} k) :=
  NatIso.ofComponents regularHomH0Iso (fun {A B} f => regularHomH0Iso_naturality f)

/-- **The inverse actual regular-Hom classes commute with coefficient maps.**
For \(f:A\to B\), \(f\gg e_B^{-1}=e_A^{-1}\gg H^0(\operatorname{Hom}(k[G],f))\).

Source: derived here. -/
@[reassoc]
theorem regularHomH0Iso_inv_naturality {A B : Rep.{u} k G} (f : A ⟶ B) :
    f.toModuleCatHom ≫ (regularHomH0Iso B).inv =
      (regularHomH0Iso A).inv ≫ (regularHomH0Functor (k := k) (G := G)).map f :=
  (regularHomH0NatIso (k := k) (G := G)).inv.naturality f

end groupCohomology
