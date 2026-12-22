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
# The incoming cokernel and the existing single-complex functor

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

private lemma toSingle_component_opcycle (K : HomologicalComplex C c) (A : C)
    (f : K ⟶ (single C c i).obj A) :
    K.d (c.prev i) i ≫ (f.f i ≫ (singleObjXSelf c i A).hom) = 0 := by
  rw [← Category.assoc, ← f.comm, single_obj_d, CategoryTheory.Limits.comp_zero,
    CategoryTheory.Limits.zero_comp]

/-- **A map from the original incoming cokernel is a native map to a single complex.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Q_i K is the incoming cokernel with projection p_K. K has homology in i.
A map from the original incoming cokernel is a native map to a single complex.
\[ \operatorname{Hom}(Q_iK,A)\simeq\operatorname{Hom}(K,S_iA) \]
**Source:** Derived here from native single and cycle component equations.
-/
def toSingleOpcyclesEquiv (K : HomologicalComplex C c) [K.HasHomology i] (A : C) :
    (K.opcycles i ⟶ A) ≃ (K ⟶ (single C c i).obj A) where
  toFun f := mkHomToSingle (K.pOpcycles i ≫ f) (fun j _ => by
    rw [← Category.assoc, K.d_pOpcycles, CategoryTheory.Limits.zero_comp])
  invFun g := K.descOpcycles (g.f i ≫ (singleObjXSelf c i A).hom) (c.prev i) rfl
    (toSingle_component_opcycle C c i K A g)
  left_inv f := by
    apply (cancel_epi (K.pOpcycles i)).1
    simp only [p_descOpcycles, mkHomToSingle_f, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  right_inv g := by
    apply to_single_hom_ext
    simp only [mkHomToSingle_f, p_descOpcycles, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

/-- **The forward map retains the original incoming projection in its degree component.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Q_i K is the incoming cokernel with projection p_K. K has homology in i.
The forward map retains the original incoming projection in its degree component.
\[ \operatorname{Hom}(Q_iK,A)\simeq\operatorname{Hom}(K,S_iA) \]
**Source:** Derived here from native single and cycle component equations.
-/
@[simp]
lemma toSingleOpcyclesEquiv_apply_f (K : HomologicalComplex C c) [K.HasHomology i]
    (A : C) (f : K.opcycles i ⟶ A) :
    (toSingleOpcyclesEquiv C c i K A f).f i =
      K.pOpcycles i ≫ f ≫ (singleObjXSelf c i A).inv := by
  exact mkHomToSingle_f _ _

/-- **The inverse map is the unique descent of the actual single-degree component.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Q_i K is the incoming cokernel with projection p_K. K has homology in i.
The inverse map is the unique descent of the actual single-degree component.
\[ \operatorname{Hom}(Q_iK,A)\simeq\operatorname{Hom}(K,S_iA) \]
**Source:** Derived here from native single and cycle component equations.
-/
@[reassoc (attr := simp)]
lemma pOpcycles_toSingleOpcyclesEquiv_symm (K : HomologicalComplex C c) [K.HasHomology i]
    (A : C) (f : K ⟶ (single C c i).obj A) :
    K.pOpcycles i ≫ (toSingleOpcyclesEquiv C c i K A).symm f =
      f.f i ≫ (singleObjXSelf c i A).hom := by
  exact K.p_descOpcycles _ _ _ _

/-- **Descent is natural for the actual native map of incoming cokernels.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Q_i K is the incoming cokernel with projection p_K. K has homology in i.
Descent is natural for the actual native map of incoming cokernels.
\[ \operatorname{Hom}(Q_iK,A)\simeq\operatorname{Hom}(K,S_iA) \]
**Source:** Derived here from native single and cycle component equations.
-/
lemma toSingleOpcyclesEquiv_symm_naturality_left (K L : HomologicalComplex C c)
    [K.HasHomology i] [L.HasHomology i] (A : C) (f : K ⟶ L)
    (g : L ⟶ (single C c i).obj A) :
    (toSingleOpcyclesEquiv C c i K A).symm (f ≫ g) =
      opcyclesMap f i ≫ (toSingleOpcyclesEquiv C c i L A).symm g := by
  apply (cancel_epi (K.pOpcycles i)).1
  simp only [Category.assoc, pOpcycles_toSingleOpcyclesEquiv_symm,
    HomologicalComplex.comp_f, p_opcyclesMap_assoc]

/-- **The forward map commutes with the original target map of single complexes.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Q_i K is the incoming cokernel with projection p_K. K has homology in i.
The forward map commutes with the original target map of single complexes.
\[ \operatorname{Hom}(Q_iK,A)\simeq\operatorname{Hom}(K,S_iA) \]
**Source:** Derived here from native single and cycle component equations.
-/
lemma toSingleOpcyclesEquiv_naturality_right (K : HomologicalComplex C c) [K.HasHomology i]
    (A B : C) (f : K.opcycles i ⟶ A) (g : A ⟶ B) :
    toSingleOpcyclesEquiv C c i K B (f ≫ g) =
      toSingleOpcyclesEquiv C c i K A f ≫ (single C c i).map g := by
  apply to_single_hom_ext
  simp only [toSingleOpcyclesEquiv_apply_f, HomologicalComplex.comp_f, single_map_f_self,
    Category.assoc, Iso.inv_hom_id_assoc]

section

variable [CategoryWithHomology C]

/-- **The native incoming-cokernel functor is left adjoint to the existing single functor.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Q_i K is the incoming cokernel with projection p_K. K has homology in i.
The native incoming-cokernel functor is left adjoint to the existing single functor.
\[ Q_i\dashv S_i \]
**Source:** Derived here from native single and cycle component equations.
-/
def opcyclesSingleAdjunction : opcyclesFunctor C c i ⊣ single C c i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K A => toSingleOpcyclesEquiv C c i K A
      homEquiv_naturality_left_symm := fun f g =>
        toSingleOpcyclesEquiv_symm_naturality_left C c i _ _ _ f g
      homEquiv_naturality_right := fun f g =>
        toSingleOpcyclesEquiv_naturality_right C c i _ _ _ f g }

/-- **The adjunction retains its original hom-set correspondence.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Q_i K is the incoming cokernel with projection p_K. K has homology in i.
The following statement retains the actual native maps and objects.
\[ \operatorname{Hom}(Q_iK,A)\simeq\operatorname{Hom}(K,S_iA) \]
**Source:** Derived here from native single and cycle component equations.
-/@[simp]
lemma opcyclesSingleAdjunction_homEquiv (K : HomologicalComplex C c) (A : C) :
    (opcyclesSingleAdjunction C c i).homEquiv K A = toSingleOpcyclesEquiv C c i K A := by
  simp only [opcyclesSingleAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- **The actual unit keeps the native incoming projection in its original degree.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Q_i K is the incoming cokernel with projection p_K. K has homology in i.
The actual unit keeps the native incoming projection in its original degree.
\[ (\eta_K)_i=s_{Q_iK}^{-1}\circ p_K \]
Here $s_A:(S_i A)_i\xrightarrow{\sim}A$ is the canonical single-degree identification.
**Source:** Derived here from native single and cycle component equations.
-/
@[simp]
lemma opcyclesSingleAdjunction_unit_f (K : HomologicalComplex C c) :
    ((opcyclesSingleAdjunction C c i).unit.app K).f i =
      K.pOpcycles i ≫ (singleObjXSelf c i (K.opcycles i)).inv := by
  rw [← (opcyclesSingleAdjunction C c i).homEquiv_id K,
    opcyclesSingleAdjunction_homEquiv, toSingleOpcyclesEquiv_apply_f]
  simp only [Category.id_comp]

/-- **The actual counit descends the original single-degree object isomorphism.**
Let C have zero morphisms and a zero object, c be a complex shape and i a degree. S_i A is the
native single; Q_i K is the incoming cokernel with projection p_K. K has homology in i.
The actual counit descends the original single-degree object isomorphism.
\[ \varepsilon_A\circ p_{S_iA}=s_A \]
Here $s_A:(S_i A)_i\xrightarrow{\sim}A$ is the canonical single-degree identification.
**Source:** Derived here from native single and cycle component equations.
-/
@[reassoc (attr := simp)]
lemma opcyclesSingleAdjunction_pOpcycles_counit (A : C) :
    ((single C c i).obj A).pOpcycles i ≫
        (opcyclesSingleAdjunction C c i).counit.app A = (singleObjXSelf c i A).hom := by
  rw [← (opcyclesSingleAdjunction C c i).homEquiv_symm_id A,
    opcyclesSingleAdjunction_homEquiv, pOpcycles_toSingleOpcyclesEquiv_symm]
  simp only [HomologicalComplex.id_f, Category.id_comp]

end

end HomologicalComplex
