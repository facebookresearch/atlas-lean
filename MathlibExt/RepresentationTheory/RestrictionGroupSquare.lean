/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# **Actual coefficient restriction along a commuting group square**

For \(\alpha c=c'\sigma\), a coefficient morphism
\(\psi:\alpha^*B'\to B\) restricts to
\(\sigma^*c'^*B'\to c^*B\). Its underlying linear map is the original
\(\psi\), and its intertwining equation uses the given group square.
This also supplies the identity coefficient map between the two indexings
of a representation over the same commuting square.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace Rep

universe u v
variable {k H H' J J' : Type u} [CommRing k]
  [Group H] [Group H'] [Group J] [Group J']

/-- **The original coefficient map restricts along the given group square.**
For \(\alpha c=c'\sigma\), the map
\(\sigma^*c'^*B'\to c^*B\) is \(x\mapsto\psi(x)\).

Source: derived here.
-/
def restrictionGroupSquare.{u, v} (c : J →* H) (c' : J' →* H')
    (α : H →* H') (σ : J →* J') (hsq : α.comp c = c'.comp σ)
    {B : Rep.{max u v} k H} {B' : Rep.{max u v} k H'} (ψ : res α B' ⟶ B) :
    res σ (res c' B') ⟶ res c B :=
  Rep.ofHom
    { __ := ψ.hom.toLinearMap
      isIntertwining' := fun j => by
        ext x
        change ψ.hom (B'.ρ (c' (σ j)) x) = B.ρ (c j) (ψ.hom x)
        have h : α (c j) = c' (σ j) := congrArg (fun f : J →* H' => f j) hsq
        rw [← h]
        exact hom_comm_apply ψ (c j) x }

/-- **The coefficient reader is the same original linear map.**
For \(x\in B'\), the restricted square map sends \(x\) to \(\psi(x)\).

Source: derived here.
-/
@[simp]
theorem restrictionGroupSquare_apply (c : J →* H) (c' : J' →* H')
    (α : H →* H') (σ : J →* J') (hsq : α.comp c = c'.comp σ)
    {B : Rep.{max u v} k H} {B' : Rep.{max u v} k H'} (ψ : res α B' ⟶ B) (x : B') :
    (restrictionGroupSquare.{u, v} c c' α σ hsq ψ).hom x = ψ.hom x := rfl

/-- **A coefficient square remains commutative after actual restriction.**
If \(\psi;\theta=\alpha^*(\theta');\psi'\), the corresponding maps from
\(\sigma^*c'^*B'\) to \(c^*C\) commute as well.

Source: derived here.
-/
theorem restrictionGroupSquare_coefficient (c : J →* H) (c' : J' →* H')
    (α : H →* H') (σ : J →* J') (hsq : α.comp c = c'.comp σ)
    {B C : Rep.{max u v} k H} {B' C' : Rep.{max u v} k H'}
    (ψ : res α B' ⟶ B) (ψ' : res α C' ⟶ C) (θ : B ⟶ C) (θ' : B' ⟶ C')
    (hψ : ψ ≫ θ = (resFunctor α).map θ' ≫ ψ') :
    restrictionGroupSquare.{u, v} c c' α σ hsq ψ ≫ (resFunctor c).map θ =
      (resFunctor σ).map ((resFunctor c').map θ') ≫
        restrictionGroupSquare.{u, v} c c' α σ hsq ψ' := by
  ext x
  exact congrArg (fun f => f.hom x) hψ

end Rep
