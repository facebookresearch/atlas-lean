/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.CoindTensorPairing

/-!
# **Original coefficient naturality of coinduction tensor maps**

For \(H\le G\), the actual tensor projection
\(A\otimes\operatorname{Coind}B\to\operatorname{Coind}(\operatorname{Res}A\otimes B)\)
commutes with a \(G\)-coefficient map on \(A\) and an \(H\)-coefficient map on \(B\).
The pointwise coinduction tensor pairing commutes with both coefficient maps as well.
The given map readers prove these squares without invertible coefficient maps,
finite index or an assumed tensor-product comparison Iso.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory
open scoped TensorProduct

namespace Rep

universe u
variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G)

/-- **The actual coinduction tensor projection commutes with both coefficient maps.**
For \(f:A\to A'\) and \(g:B\to B'\), the original square is
\((f\otimes\operatorname{Coind}g)\gg p_{A',B'}=p_{A,B}\gg
\operatorname{Coind}(\operatorname{Res}f\otimes g)\).

Source: derived here. -/
@[reassoc]
theorem coindTensorProjection_naturality {A A' : Rep.{u} k G} {B B' : Rep.{u} k H}
    (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ coindMap H.subtype g) ≫ coindTensorProjection H A' B' =
      coindTensorProjection H A B ≫ coindMap H.subtype
        ((resFunctor H.subtype).map f ⊗ₘ g) := by
  apply hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext'
  intro a b
  apply Subtype.ext
  funext x
  change ((coindTensorProjection H A' B').hom
      (f.hom a ⊗ₜ[k] ((coindMap H.subtype g).hom b))).val x =
    ((resFunctor H.subtype).map f ⊗ₘ g).hom
      (((coindTensorProjection H A B).hom (a ⊗ₜ[k] b)).val x)
  rw [coindTensorProjection_tmul_apply, coindTensorProjection_tmul_apply]
  change A'.ρ x (f.hom a) ⊗ₜ[k] g.hom (b.val x) =
    f.hom (A.ρ x a) ⊗ₜ[k] g.hom (b.val x)
  rw [hom_comm_apply]

/-- **The actual pointwise coinduction tensor pairing commutes with both coefficient maps.**
For \(f:A\to A'\) and \(g:B\to B'\), the original square is
\((\operatorname{Coind}f\otimes\operatorname{Coind}g)\gg m_{A',B'}=
m_{A,B}\gg\operatorname{Coind}(f\otimes g)\).

Source: derived here. -/
@[reassoc]
theorem coindTensorPairing_naturality {A A' B B' : Rep.{u} k H}
    (f : A ⟶ A') (g : B ⟶ B') :
    (coindMap H.subtype f ⊗ₘ coindMap H.subtype g) ≫ coindTensorPairing H A' B' =
      coindTensorPairing H A B ≫ coindMap H.subtype (f ⊗ₘ g) := by
  apply hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext'
  intro a b
  apply Subtype.ext
  funext x
  change ((coindTensorPairing H A' B').hom
      (((coindMap H.subtype f).hom a) ⊗ₜ[k] ((coindMap H.subtype g).hom b))).val x =
    (f ⊗ₘ g).hom (((coindTensorPairing H A B).hom (a ⊗ₜ[k] b)).val x)
  rw [coindTensorPairing_tmul_apply, coindTensorPairing_tmul_apply]
  rfl

/-- **The two actual coinduction tensor-projection coefficient routes have the same reader.**
On \(a\otimes F\) at \(x\), both routes equal \(f(xa)\otimes g(F(x))\).

Source: derived here. -/
theorem coindTensorProjection_coefficient_routes {A A' : Rep.{u} k G} {B B' : Rep.{u} k H}
    (f : A ⟶ A') (g : B ⟶ B') (a : A) (b : coind H.subtype B) (x : G) :
    (((f ⊗ₘ coindMap H.subtype g) ≫ coindTensorProjection H A' B').hom
      (a ⊗ₜ[k] b)).val x = f.hom (A.ρ x a) ⊗ₜ[k] g.hom (b.val x) := by
  change ((coindTensorProjection H A' B').hom
    (f.hom a ⊗ₜ[k] ((coindMap H.subtype g).hom b))).val x = _
  rw [coindTensorProjection_tmul_apply]
  change A'.ρ x (f.hom a) ⊗ₜ[k] g.hom (b.val x) = _
  rw [hom_comm_apply]

end Rep
