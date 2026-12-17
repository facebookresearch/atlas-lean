/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.LocalMappedProjectiveAdjunction

/-!
**Right-adjoint functor-isomorphism transport of a locally derived adjunction.**

Let $F\dashv G$ be additive and let $G\simeq H$ be an actual natural
isomorphism of right-adjoint functors. The local mapped resolution of a supplied
$P$ is unchanged. The locally derived Ext comparison for the transported
adjunction is the original comparison followed by the coefficient isomorphism
$G(Y)\to H(Y)$.

The proof uses native Ext generators and the native Hom adjunction transport.
No new Ext comparison isomorphism or exact-functor hypothesis is an input.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Adjunction

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {F : C ⥤ D} {G H : D ⥤ C} [F.Additive]
  (adj : F ⊣ G) (I : G ≅ H) {X : C} (P : ProjectiveResolution X)
  (hP : ∀ i : ℕ, Projective (F.obj (P.complex.X i)))
  (hπ : HomologicalComplex.QuasiIso (ProjectiveResolution.localMappedAugmentation F P))

/-- **Local Ext comparison under an actual right-adjoint isomorphism.**

For $I:G\simeq H$, a local mapped model of $P$, $Y\in D$ and a natural
degree $n$, the Ext image under the transported adjunction $F\dashv H$
is the original image postcomposed with the degree-zero class of $I_Y:G(Y)\to H(Y)$.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_ofNatIsoRight (Y : D) (n : ℕ)
    (e : Ext.{wD} (F.obj X) Y n) :
    (adj.ofNatIsoRight I).extAddEquivOfLocalMappedResolution P hP hπ Y n e =
      (adj.extAddEquivOfLocalMappedResolution P hP hπ Y n e).comp
        (Ext.mk₀ (I.hom.app Y)) (add_zero n) := by
  obtain ⟨f, hf, rfl⟩ :=
    (ProjectiveResolution.localMappedResolution F P hP hπ).extMk_surjective e (n + 1) rfl
  rw [extAddEquivOfLocalMappedResolution_extMk,
    extAddEquivOfLocalMappedResolution_extMk, P.extMk_comp_mk₀,
    Adjunction.homEquiv_ofNatIsoRight_apply]

end CategoryTheory.Adjunction
