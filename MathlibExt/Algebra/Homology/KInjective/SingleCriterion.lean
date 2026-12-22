/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.ShortExactTestComplex
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# K-injectivity detects injectivity of a single object

In an arbitrary abelian category, the integer single cochain complex on I
in degree zero is K-injective exactly when I is injective. The forward
direction tests the actual short exact complex of a monomorphism and its
cokernel. Its zero homotopy yields the required extension through the
original monomorphism.

The reverse direction is the existing native bounded-below theorem for
complexes of injective objects. No enough-injectives hypothesis is used.
Native isomorphism and shift transport remain the existing KI APIs.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The single complex is K-injective by the native bounded-below theorem;
the zero terms and the original degree-zero injective object supply all its hypotheses. -/
theorem isKInjective_single_zero_of_injective (I : C) [Injective I] :
    ((HomologicalComplex.single C (.up ℤ) 0).obj I).IsKInjective := by
  let K := (HomologicalComplex.single C (.up ℤ) 0).obj I
  letI : K.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 I i (by omega)
  letI : ∀ i : ℤ, Injective (K.X i) := by
    intro i
    by_cases hi : i = 0
    · subst i
      exact Injective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 I).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 I i hi).injective
  exact CochainComplex.isKInjective_of_injective K 0

/-- The native KI condition on the actual single complex supplies an
extension through every monomorphism, using its actual three-term cokernel test. -/
theorem injective_of_isKInjective_single_zero (I : C)
    [((HomologicalComplex.single C (.up ℤ) 0).obj I).IsKInjective] : Injective I := by
  refine ⟨?_⟩
  intro X Y g f hf
  let S : ShortComplex C := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel f
      mono_f := hf
      epi_g := inferInstance }
  obtain ⟨h⟩ := CochainComplex.IsKInjective.nonempty_homotopy_zero
    (S.cochainTestToSingle g) (S.cochainTestComplex_acyclic hS)
  exact ⟨S.extensionOfCochainTestHomotopy g h, S.extensionOfCochainTestHomotopy_comp g h⟩

/-- A single integer cochain complex is K-injective exactly when its
original object is injective. Both directions use the actual native single object. -/
theorem isKInjective_single_zero_iff (I : C) :
    ((HomologicalComplex.single C (.up ℤ) 0).obj I).IsKInjective ↔ Injective I := by
  constructor
  · intro h
    letI := h
    exact injective_of_isKInjective_single_zero I
  · intro h
    letI := h
    exact isKInjective_single_zero_of_injective I

/-- The criterion detects the same object after an actual cochain isomorphism;
the proof reuses native KI isomorphism transport. -/
theorem isKInjective_iff_injective_of_single_zero_iso {I : C} {K : CochainComplex C ℤ}
    (e : K ≅ (HomologicalComplex.single C (.up ℤ) 0).obj I) :
    K.IsKInjective ↔ Injective I :=
  (CochainComplex.isKInjective_iff_of_iso e).trans (isKInjective_single_zero_iff I)

end CochainComplex
