/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# The original Ext boundary under an actual short-exact cochain augmentation

Let $S$ be short exact in an abelian category $C$, let $E$ be short exact in cochain
complexes, and let $a:S[0]\to E$ be an actual short-complex morphism. The native
triangle boundary of $E$ commutes with the original Ext-one class of $S$ through the
actual first and third components of $a$.

If the third component is a quasi-isomorphism, its inverse in the derived category
expresses the original triangle boundary. Degree-zero points compute the native
Yoneda boundary $\operatorname{Ext.mk}_0(f);[S]$ under the same augmentation.
No comparison, connecting square, or injective-model outcome is an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u v w

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{v} C] [HasDerivedCategory.{w} C]

/-- **An actual augmentation retains the original native Ext-one boundary.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasExt}^{v}\ C$ and $\mathrm{HasDerivedCategory}^{w}\ C$.
For short exact $S$ in $C$, short exact $E$ in $\operatorname{Cochain}(C,\mathbb Z)$,
and an actual morphism $a:S[0]\to E$, one has
$[S].\mathrm{hom};Q(a_1)[1]=Q(a_3);\partial_E$.
Here $Q$ is the native localization and $\partial_E$ its native triangle boundary.

Source: derived here. -/
lemma originalExtBoundary_augmentation {S : ShortComplex C} (hS : S.ShortExact)
    {E : ShortComplex (CochainComplex C ℤ)} (hE : E.ShortExact)
    (a : S.map (HomologicalComplex.single C (.up ℤ) 0) ⟶ E) :
    hS.extClass.hom ≫ (DerivedCategory.Q.map a.τ₁)⟦(1 : ℤ)⟧' =
      DerivedCategory.Q.map a.τ₃ ≫ DerivedCategory.triangleOfSESδ hE := by
  simpa only [ShortComplex.ShortExact.extClass_hom, ShortComplex.ShortExact.singleδ] using
    DerivedCategory.triangleOfSESδ_naturality
      (hS.map_of_exact (HomologicalComplex.single C (.up ℤ) 0)) hE a

/-- **A quasi-isomorphic augmentation computes the actual cochain triangle boundary.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasExt}^{v}\ C$ and $\mathrm{HasDerivedCategory}^{w}\ C$.
Let $S$ be short exact in $C$ and $E$ short exact in $\operatorname{Cochain}(C,\mathbb Z)$.
Here $S[0]$ is the native degree-zero single complex, $Q$ the native localization,
and $\partial_E$ the native triangle boundary of $E$.
For the actual $a:S[0]\to E$, suppose $a_3$ is quasi-isomorphic.
The native localization earns its inverse, and
$\partial_E=Q(a_3)^{-1};[S].\mathrm{hom};Q(a_1)[1]$.
The inverse is of the actual given augmentation component.

Source: derived here. -/
lemma originalExtBoundary_augmentation_inv {S : ShortComplex C} (hS : S.ShortExact)
    {E : ShortComplex (CochainComplex C ℤ)} (hE : E.ShortExact)
    (a : S.map (HomologicalComplex.single C (.up ℤ) 0) ⟶ E) [HomologicalComplex.QuasiIso a.τ₃] :
    DerivedCategory.triangleOfSESδ hE =
      inv (DerivedCategory.Q.map a.τ₃) ≫ hS.extClass.hom ≫
        (DerivedCategory.Q.map a.τ₁)⟦(1 : ℤ)⟧' := by
  let q := DerivedCategory.Q.map a.τ₃
  let d := DerivedCategory.triangleOfSESδ hE
  have h := originalExtBoundary_augmentation hS hE a
  calc
    d = (inv q ≫ q) ≫ d := by rw [IsIso.inv_hom_id, Category.id_comp]
    _ = inv q ≫ (q ≫ d) := Category.assoc _ _ _
    _ = inv q ≫ (hS.extClass.hom ≫ (DerivedCategory.Q.map a.τ₁)⟦(1 : ℤ)⟧') := by
      exact congrArg (fun k => inv q ≫ k) h.symm
    _ = _ := (Category.assoc _ _ _).symm

/-- **An original Hom point gives its actual native Yoneda boundary after augmentation.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasExt}^{v}\ C$ and $\mathrm{HasDerivedCategory}^{w}\ C$.
Let $S$ be short exact in $C$ and $E$ short exact in $\operatorname{Cochain}(C,\mathbb Z)$.
Here $S[0]$ is the native degree-zero single complex, $Q$ the native localization,
and $\partial_E$ the native triangle boundary of $E$.
For actual $a:S[0]\to E$, $T:C$ and $f:T\to S_3$, one has
$(\operatorname{Ext.mk}_0(f);[S]).\mathrm{hom};Q(a_1)[1]
=\operatorname{single}(f);Q(a_3);\partial_E$.
Thus the original positive Ext-one boundary is computed on the original augmentation.

Source: derived here. -/
lemma originalExtBoundary_augmentation_point {S : ShortComplex C} (hS : S.ShortExact)
    {E : ShortComplex (CochainComplex C ℤ)} (hE : E.ShortExact)
    (a : S.map (HomologicalComplex.single C (.up ℤ) 0) ⟶ E)
    {T : C} (f : T ⟶ S.X₃) :
    ((Ext.mk₀ f).comp hS.extClass (zero_add 1)).hom ≫
        (DerivedCategory.Q.map a.τ₁)⟦(1 : ℤ)⟧' =
      (DerivedCategory.singleFunctor C 0).map f ≫ DerivedCategory.Q.map a.τ₃ ≫
        DerivedCategory.triangleOfSESδ hE := by
  rw [← Ext.singleFunctor_map_comp_hom, Category.assoc,
    originalExtBoundary_augmentation hS hE a]

end CategoryTheory.Abelian
