/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionSingleCocycles

/-!
**Single-target cohomology classes under an additive adjunction.**

Let $F\dashv G$ be an additive adjunction between preadditive categories with
zero objects. For an integer cochain complex $K$, an object $Y$ of the target
category and $p+n=q$, the actual single-target cocycle equivalence identifies
the cohomology classes from $F(K)$ to $Y[q]$ with those from $K$ to $G(Y)[q]$.

Both quotient maps are obtained from the existing quotient of cocycles by
coboundaries. The inverse equalities follow from the Hom adjunction after
passing to that quotient. No exact functor or supplied cohomology isomorphism is assumed.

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

/-- **Forward map on the quotient of single-target cocycles.**

For $p+n=q$, $p'+1=p$ and $p+1=p''$, the single-target cocycle equivalence
descends to an additive map on cohomology classes, because it sends the
outgoing differential image to the outgoing differential image.

Source: derived here.
-/
def adjunctionSingleTargetClassMap (p' p p'' q n : ℤ)
    (h : p + n = q) (hp : p' + 1 = p) (hp'' : p + 1 = p'') :
    CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K) ((singleFunctor D q).obj Y) n →+
      CohomologyClass K ((singleFunctor C q).obj (G.obj Y)) n :=
  CohomologyClass.descAddMonoidHom
    ((CohomologyClass.mkAddMonoidHom K ((singleFunctor C q).obj (G.obj Y)) n).comp
      (adjunctionSingleTargetCocycleAddEquiv adj K Y p' p q n h hp).toAddMonoidHom)
    (by
      intro z hz
      change CohomologyClass.mk
        (adjunctionSingleTargetCocycleAddEquiv adj K Y p' p q n h hp z) = 0
      exact (CohomologyClass.mk_eq_zero_iff _).2
        ((adjunctionSingleTargetCocycleAddEquiv_mem_coboundaries_iff
          adj K Y p' p p'' q n h hp hp'' z).1 hz))

/-- **Inverse map on the quotient of single-target cocycles.**

For $p+n=q$, $p'+1=p$ and $p+1=p''$, the inverse cocycle equivalence
descends to an additive map on cohomology classes. Its descent uses reflection
of the outgoing differential image, rather than a supplied inverse on cohomology.

Source: derived here.
-/
def adjunctionSingleTargetClassMapInv (p' p p'' q n : ℤ)
    (h : p + n = q) (hp : p' + 1 = p) (hp'' : p + 1 = p'') :
    CohomologyClass K ((singleFunctor C q).obj (G.obj Y)) n →+
      CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K) ((singleFunctor D q).obj Y) n :=
  CohomologyClass.descAddMonoidHom
    ((CohomologyClass.mkAddMonoidHom ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((singleFunctor D q).obj Y) n).comp
        (adjunctionSingleTargetCocycleAddEquiv adj K Y p' p q n h hp).symm.toAddMonoidHom)
    (by
      intro z hz
      change CohomologyClass.mk
        ((adjunctionSingleTargetCocycleAddEquiv adj K Y p' p q n h hp).symm z) = 0
      apply (CohomologyClass.mk_eq_zero_iff _).2
      apply (adjunctionSingleTargetCocycleAddEquiv_mem_coboundaries_iff
        adj K Y p' p p'' q n h hp hp''
          ((adjunctionSingleTargetCocycleAddEquiv adj K Y p' p q n h hp).symm z)).2
      simpa only [AddEquiv.apply_symm_apply] using hz)

/-- **Forward class map on a cocycle representative.**

For the indicated integer degrees, the forward quotient map sends the class
of a cocycle $z:F(K)\to Y[q]$ to the class of its adjoint cocycle.

Source: derived here.
-/
theorem adjunctionSingleTargetClassMap_mk (p' p p'' q n : ℤ)
    (h : p + n = q) (hp : p' + 1 = p) (hp'' : p + 1 = p'')
    (z : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) ((singleFunctor D q).obj Y) n) :
    adjunctionSingleTargetClassMap adj K Y p' p p'' q n h hp hp''
      (CohomologyClass.mk z) =
      CohomologyClass.mk (adjunctionSingleTargetCocycleAddEquiv adj K Y p' p q n h hp z) := rfl

/-- **Inverse class map on a cocycle representative.**

For the indicated integer degrees, the inverse quotient map sends the class
of a cocycle $z:K\to G(Y)[q]$ to the class of its inverse adjoint cocycle.

Source: derived here.
-/
theorem adjunctionSingleTargetClassMapInv_mk (p' p p'' q n : ℤ)
    (h : p + n = q) (hp : p' + 1 = p) (hp'' : p + 1 = p'')
    (z : Cocycle K ((singleFunctor C q).obj (G.obj Y)) n) :
    adjunctionSingleTargetClassMapInv adj K Y p' p p'' q n h hp hp''
      (CohomologyClass.mk z) =
      CohomologyClass.mk ((adjunctionSingleTargetCocycleAddEquiv adj K Y p' p q n h hp).symm z) := rfl

/-- **Forward and inverse single-target class maps are left inverses.**

For $p+n=q$, $p'+1=p$ and $p+1=p''$, taking the adjoint class and then
the inverse adjoint class recovers every original class from $F(K)$ to $Y[q]$.

Source: derived here.
-/
theorem adjunctionSingleTargetClassMap_left_inverse (p' p p'' q n : ℤ)
    (h : p + n = q) (hp : p' + 1 = p) (hp'' : p + 1 = p'') :
    Function.LeftInverse
      (adjunctionSingleTargetClassMapInv adj K Y p' p p'' q n h hp hp'')
      (adjunctionSingleTargetClassMap adj K Y p' p p'' q n h hp hp'') := by
  intro e
  obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective e
  rw [adjunctionSingleTargetClassMap_mk, adjunctionSingleTargetClassMapInv_mk,
    AddEquiv.symm_apply_apply]

/-- **Forward and inverse single-target class maps are right inverses.**

For $p+n=q$, $p'+1=p$ and $p+1=p''$, taking the inverse adjoint class
and then the adjoint class recovers every original class from $K$ to $G(Y)[q]$.

Source: derived here.
-/
theorem adjunctionSingleTargetClassMap_right_inverse (p' p p'' q n : ℤ)
    (h : p + n = q) (hp : p' + 1 = p) (hp'' : p + 1 = p'') :
    Function.RightInverse
      (adjunctionSingleTargetClassMapInv adj K Y p' p p'' q n h hp hp'')
      (adjunctionSingleTargetClassMap adj K Y p' p p'' q n h hp hp'') := by
  intro e
  obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective e
  rw [adjunctionSingleTargetClassMapInv_mk, adjunctionSingleTargetClassMap_mk,
    AddEquiv.apply_symm_apply]

/-- **Additive single-target cohomology equivalence.**

For $p+n=q$, $p'+1=p$ and $p+1=p''$, the Hom adjunction induces the
additive equivalence of the actual cohomology quotient groups
$H^n\operatorname{Hom}(F(K),Y[q])\simeq H^n\operatorname{Hom}(K,G(Y)[q])$.
Only additivity is assumed for the left adjoint.

Source: derived here.
-/
def adjunctionSingleTargetClassAddEquiv (p' p p'' q n : ℤ)
    (h : p + n = q) (hp : p' + 1 = p) (hp'' : p + 1 = p'') :
    CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K) ((singleFunctor D q).obj Y) n ≃+
      CohomologyClass K ((singleFunctor C q).obj (G.obj Y)) n where
  toFun := adjunctionSingleTargetClassMap adj K Y p' p p'' q n h hp hp''
  invFun := adjunctionSingleTargetClassMapInv adj K Y p' p p'' q n h hp hp''
  left_inv := adjunctionSingleTargetClassMap_left_inverse adj K Y p' p p'' q n h hp hp''
  right_inv := adjunctionSingleTargetClassMap_right_inverse adj K Y p' p p'' q n h hp hp''
  map_add' := (adjunctionSingleTargetClassMap adj K Y p' p p'' q n h hp hp'').map_add

/-- **Single-object degree-zero target with canonical integer indices.**

For $n\in\mathbb Z$, use $p=-n$, $p'=-n-1$, $p''=-n+1$ and $q=0$.
The resulting equivalence identifies classes from $F(K)$ to $Y[0]$ with
classes from $K$ to $G(Y)[0]$ in degree $n$.

Source: derived here.
-/
def adjunctionSingleZeroClassAddEquiv (n : ℤ) :
    CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K) ((singleFunctor D 0).obj Y) n ≃+
      CohomologyClass K ((singleFunctor C 0).obj (G.obj Y)) n :=
  adjunctionSingleTargetClassAddEquiv adj K Y (-n - 1) (-n) (-n + 1) 0 n
    (by omega) (by omega) (by omega)

/-- **Single-object cohomology adjunction on a constructed cocycle.**

For $p+n=q$, $p'+1=p$ and a closed map $f:F(K^p)\to Y$,
the cohomology equivalence sends the class of its single-target cocycle to
the class of the adjoint cocycle. No expected class value is assumed.

Source: derived here.
-/
theorem adjunctionSingleTargetClassAddEquiv_mk_toSingle
    (p' p p'' q n : ℤ) (h : p + n = q) (hp : p' + 1 = p) (hp'' : p + 1 = p'')
    (f : F.obj (K.X p) ⟶ Y) (hf : F.map (K.d p' p) ≫ f = 0) :
    adjunctionSingleTargetClassAddEquiv adj K Y p' p p'' q n h hp hp''
      (CohomologyClass.mk (Cocycle.toSingleMk f h p' hp hf)) =
      CohomologyClass.mk (Cocycle.toSingleMk (adj.homEquiv (K.X p) Y f) h p' hp
        ((adjunction_singleTarget_cycle_iff adj K Y p' p f).1 hf)) := by
  change adjunctionSingleTargetClassMap adj K Y p' p p'' q n h hp hp'' _ = _
  rw [adjunctionSingleTargetClassMap_mk, adjunctionSingleTargetCocycleAddEquiv_toSingleMk]

end CochainComplex.HomComplex
