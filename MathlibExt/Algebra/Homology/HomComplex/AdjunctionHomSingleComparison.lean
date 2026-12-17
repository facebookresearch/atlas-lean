/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionHomClasses
public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionSingleCohomology

/-!
**The arbitrary-target Hom adjunction agrees with the single-target kernel reader.**

Let $F\dashv G$ be additive between preadditive categories with zero
objects, $K$ an integer complex, and $Y[q]$ a single target complex.
The general Hom adjunction has target $G(Y[q])$. The original native
mapped-single isomorphism $s_G:G(Y[q])\simeq G(Y)[q]$ identifies it with
the target of the existing incoming-kernel and outgoing-image single-target reader.

After postcomposition by $s_G$, the general cocycle and Hom class
adjunctions are exactly those existing single-target maps, with all original
integer degrees and signs. No new single-target model or output Iso is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
  (adj : F ⊣ G) (K : CochainComplex C ℤ) (Y : D)

/-- **Cocycle comparison through the original mapped-single isomorphism.**

For $p+n=q$, $p'+1=p$ and a native cocycle $z:F(K)\to Y[q]$,
the single-target kernel reader equals the general cocycle adjunction followed
by the original native isomorphism $s_G:G(Y[q])\to G(Y)[q]$.
Its degree-$q$ component is the original mapped single-object coordinate.

Source: derived here.
-/
theorem adjunctionHomCocycleAddEquiv_single
    (p' p q n : ℤ) (h : p + n = q) (hp : p' + 1 = p)
    (z : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) ((singleFunctor D q).obj Y) n) :
    letI : G.Additive := adj.right_adjoint_additive
    adjunctionSingleTargetCocycleAddEquiv adj K Y p' p q n h hp z =
      (adjunctionHomCocycleAddEquiv adj K ((singleFunctor D q).obj Y) n z).postcomp
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) q).hom.app Y) := by
  letI : G.Additive := adj.right_adjoint_additive
  apply (singleTargetCocycleKernelAddEquiv K (G.obj Y) p' p q n h hp).injective
  apply Subtype.ext
  rw [adjunctionSingleTargetCocycleAddEquiv_kernel, singleTargetCocycleKernelAddEquiv_coe,
    singleTargetCocycleKernelAddEquiv_coe]
  change adj.homEquiv (K.X p) Y
      (z.1.v p q h ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) q Y).hom) =
    (((adjunctionHomCochainAddEquiv adj K ((singleFunctor D q).obj Y) n z.1).comp
      (Cochain.ofHom ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) q).hom.app Y))
        (add_zero n)).v p q h) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) q (G.obj Y)).hom
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, adjunctionHomCochainAddEquiv_v,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    adj.homEquiv_naturality_right]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Class quotient comparison with the original single-target adjunction.**

For $p+n=q$, $p'+1=p$, $p+1=p''$ and a native class $e:F(K)\to Y[q]$,
the existing single-target class adjunction is the general actual Hom class
adjunction followed by postcomposition with the native mapped-single coordinate.
The quotient and its signed differential image are the original ones.

Source: derived here.
-/
theorem adjunctionHomClassAddEquiv_single
    (p' p p'' q n : ℤ) (h : p + n = q) (hp : p' + 1 = p) (hp'' : p + 1 = p'')
    (e : CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K) ((singleFunctor D q).obj Y) n) :
    letI : G.Additive := adj.right_adjoint_additive
    adjunctionSingleTargetClassAddEquiv adj K Y p' p p'' q n h hp hp'' e =
      CohomologyClass.postcompMap
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) q).hom.app Y)
        (adjunctionHomClassAddEquiv adj K ((singleFunctor D q).obj Y) n e) := by
  letI : G.Additive := adj.right_adjoint_additive
  obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective e
  change adjunctionSingleTargetClassMap adj K Y p' p p'' q n h hp hp'' (CohomologyClass.mk z) = _
  rw [adjunctionSingleTargetClassMap_mk, adjunctionHomClassAddEquiv_mk,
    CohomologyClass.postcompMap_mk, adjunctionHomCocycleAddEquiv_single]

end CochainComplex.HomComplex
