/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Single complexes and the actual cycles functor

**Mathematical context.**
The ambient categories carry the native zero morphisms and homology objects required by the
displayed functors. Complex shapes and degrees are arbitrary, including self-loops. Singles use
a native zero object; cycles are outgoing kernels and opcycles are incoming cokernels.

The local preservation assumptions in the statements apply only to their actual chosen kernel,
cokernel, limit or colimit diagrams; no ambient completeness is required.

**Source:** Derived here from Mathlib’s native constructors and universal properties.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u v w

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
variable {ι : Type w} [DecidableEq ι] (c : ComplexShape ι) (i : ι)

private lemma fromSingle_component_cycle (A : C) (K : HomologicalComplex C c)
    (f : (single C c i).obj A ⟶ K) :
    ((singleObjXSelf c i A).inv ≫ f.f i) ≫ K.d i (c.next i) = 0 := by
  rw [Category.assoc, f.comm, single_obj_d, CategoryTheory.Limits.zero_comp,
    CategoryTheory.Limits.comp_zero]

/-- **The original component of a single-complex map factors uniquely through native cycles.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Z_i K is the outgoing kernel with inclusion ι_K. K has homology in i.
The original component of a single-complex map factors uniquely through native cycles.
\[ \operatorname{Hom}(S_i A,K)\simeq\operatorname{Hom}(A,Z_i K) \]
**Source:** Derived here from native single and cycle component equations.
-/
def fromSingleCyclesEquiv (A : C) (K : HomologicalComplex C c) [K.HasHomology i] :
    ((single C c i).obj A ⟶ K) ≃ (A ⟶ K.cycles i) where
  toFun f := K.liftCycles ((singleObjXSelf c i A).inv ≫ f.f i) (c.next i) rfl
    (fromSingle_component_cycle C c i A K f)
  invFun g := mkHomFromSingle (g ≫ K.iCycles i) (fun j _ => by
    rw [Category.assoc, K.iCycles_d, CategoryTheory.Limits.comp_zero])
  left_inv f := by
    apply from_single_hom_ext
    simp only [mkHomFromSingle_f, liftCycles_i, Iso.hom_inv_id_assoc]
  right_inv g := by
    apply (cancel_mono (K.iCycles i)).1
    simp only [liftCycles_i, mkHomFromSingle_f, Iso.inv_hom_id_assoc]

/-- **The forward correspondence retains the actual source component and native inclusion.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Z_i K is the outgoing kernel with inclusion ι_K. K has homology in i.
The forward correspondence retains the actual source component and native inclusion.
\[ \iota_K\circ\kappa(f)=f_i\circ s_A^{-1} \]
Here $s_A:(S_i A)_i\xrightarrow{\sim}A$ is the canonical single-degree identification.
**Source:** Derived here from native single and cycle component equations.
-/
@[reassoc (attr := simp)]
lemma fromSingleCyclesEquiv_apply_iCycles (A : C) (K : HomologicalComplex C c)
    [K.HasHomology i] (f : (single C c i).obj A ⟶ K) :
    fromSingleCyclesEquiv C c i A K f ≫ K.iCycles i =
      (singleObjXSelf c i A).inv ≫ f.f i := by
  exact K.liftCycles_i _ _ _ _

/-- **The inverse correspondence is the original cycle inclusion in degree `i`.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Z_i K is the outgoing kernel with inclusion ι_K. K has homology in i.
The inverse correspondence is the original cycle inclusion in degree `i`.
\[ (\kappa^{-1}(g))_i=\iota_K\circ g\circ s_A \]
Here $s_A:(S_i A)_i\xrightarrow{\sim}A$ is the canonical single-degree identification.
**Source:** Derived here from native single and cycle component equations.
-/
@[simp]
lemma fromSingleCyclesEquiv_symm_apply_f (A : C) (K : HomologicalComplex C c)
    [K.HasHomology i] (g : A ⟶ K.cycles i) :
    ((fromSingleCyclesEquiv C c i A K).symm g).f i =
      (singleObjXSelf c i A).hom ≫ g ≫ K.iCycles i := by
  exact mkHomFromSingle_f _ _

/-- **The inverse correspondence commutes with the native single-complex source map.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Z_i K is the outgoing kernel with inclusion ι_K. K has homology in i.
The inverse correspondence commutes with the native single-complex source map.
\[ \operatorname{Hom}(S_i A,K)\simeq\operatorname{Hom}(A,Z_i K) \]
**Source:** Derived here from native single and cycle component equations.
-/
lemma fromSingleCyclesEquiv_symm_naturality_left (A A' : C)
    (K : HomologicalComplex C c) [K.HasHomology i] (a : A' ⟶ A)
    (g : A ⟶ K.cycles i) :
    (fromSingleCyclesEquiv C c i A' K).symm (a ≫ g) =
      (single C c i).map a ≫ (fromSingleCyclesEquiv C c i A K).symm g := by
  apply from_single_hom_ext
  simp only [fromSingleCyclesEquiv_symm_apply_f, HomologicalComplex.comp_f,
    single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

/-- **The forward correspondence commutes with the original complex map on cycles.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Z_i K is the outgoing kernel with inclusion ι_K. K has homology in i.
The forward correspondence commutes with the original complex map on cycles.
\[ \operatorname{Hom}(S_i A,K)\simeq\operatorname{Hom}(A,Z_i K) \]
**Source:** Derived here from native single and cycle component equations.
-/
lemma fromSingleCyclesEquiv_naturality_right (A : C) (K L : HomologicalComplex C c)
    [K.HasHomology i] [L.HasHomology i] (f : (single C c i).obj A ⟶ K) (g : K ⟶ L) :
    fromSingleCyclesEquiv C c i A L (f ≫ g) =
      fromSingleCyclesEquiv C c i A K f ≫ cyclesMap g i := by
  apply (cancel_mono (L.iCycles i)).1
  simp only [Category.assoc, cyclesMap_i, fromSingleCyclesEquiv_apply_iCycles_assoc,
    fromSingleCyclesEquiv_apply_iCycles, HomologicalComplex.comp_f]

section

variable [CategoryWithHomology C]

/-- **The existing single-complex functor is left adjoint to the native cycles functor.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Z_i K is the outgoing kernel with inclusion ι_K. K has homology in i.
The existing single-complex functor is left adjoint to the native cycles functor.
\[ S_i\dashv Z_i \]
**Source:** Derived here from native single and cycle component equations.
-/
def singleCyclesAdjunction : single C c i ⊣ cyclesFunctor C c i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A K => fromSingleCyclesEquiv C c i A K
      homEquiv_naturality_left_symm := fun a g =>
        fromSingleCyclesEquiv_symm_naturality_left C c i _ _ _ a g
      homEquiv_naturality_right := fun f g =>
        fromSingleCyclesEquiv_naturality_right C c i _ _ _ f g }

/-- **The adjunction uses the original component-to-cycles correspondence.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Z_i K is the outgoing kernel with inclusion ι_K. K has homology in i.
The adjunction uses the original component-to-cycles correspondence.
\[ \operatorname{Hom}(S_i A,K)\simeq\operatorname{Hom}(A,Z_i K) \]
**Source:** Derived here from native single and cycle component equations.
-/
@[simp]
lemma singleCyclesAdjunction_homEquiv (A : C) (K : HomologicalComplex C c) :
    (singleCyclesAdjunction C c i).homEquiv A K = fromSingleCyclesEquiv C c i A K := by
  simp only [singleCyclesAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- **The unit is the actual native cycle lift of the original single-degree identity.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Z_i K is the outgoing kernel with inclusion ι_K. K has homology in i.
The unit is the actual native cycle lift of the original single-degree identity.
\[ \iota_{S_iA}\circ\eta_A=s_A^{-1} \]
Here $s_A:(S_i A)_i\xrightarrow{\sim}A$ is the canonical single-degree identification.
**Source:** Derived here from native single and cycle component equations.
-/
@[reassoc (attr := simp)]
lemma singleCyclesAdjunction_unit_iCycles (A : C) :
    (singleCyclesAdjunction C c i).unit.app A ≫ ((single C c i).obj A).iCycles i =
      (singleObjXSelf c i A).inv := by
  rw [← (singleCyclesAdjunction C c i).homEquiv_id A,
    singleCyclesAdjunction_homEquiv, fromSingleCyclesEquiv_apply_iCycles]
  simp only [HomologicalComplex.id_f, Category.comp_id]

/-- **The counit has the original native cycle inclusion as its degree-`i` component.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Z_i K is the outgoing kernel with inclusion ι_K. K has homology in i.
The counit has the original native cycle inclusion as its degree-`i` component.
\[ (\varepsilon_K)_i=\iota_K\circ s_{Z_iK} \]
Here $s_A:(S_i A)_i\xrightarrow{\sim}A$ is the canonical single-degree identification.
**Source:** Derived here from native single and cycle component equations.
-/
@[simp]
lemma singleCyclesAdjunction_counit_f (K : HomologicalComplex C c) :
    ((singleCyclesAdjunction C c i).counit.app K).f i =
      (singleObjXSelf c i (K.cycles i)).hom ≫ K.iCycles i := by
  rw [← (singleCyclesAdjunction C c i).homEquiv_symm_id K,
    singleCyclesAdjunction_homEquiv, fromSingleCyclesEquiv_symm_apply_f]
  simp only [Category.id_comp]

end

end HomologicalComplex
