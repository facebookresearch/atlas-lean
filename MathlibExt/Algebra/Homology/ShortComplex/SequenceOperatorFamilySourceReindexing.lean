/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceSourceTransformationCoherence
public import MathlibExt.Algebra.Homology.ShortComplex.SequenceOperatorCoefficientFamilyNaturality

/-!
# Actual operator families under arbitrary source-category pullback

For F:D→C and original sequence operator-family data A, evaluate every
operator at F(X), retaining all three operator index types and original
selectors. Source-square equations use original F.map u. Thus the existing
operator-family construction earns exactly the pullback compatible kernels.
An actual source transformation η:F→G supplies its own operator intertwiners
from A's original source squares, without assumed kernel preservation.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.SequenceOperatorFamilies

universe uC vC uD vD uR v uJ uK uH

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {R : Type uR} [Ring R] {L : C ⥤ ShortComplex (ModuleCat.{v} R)}
  {J : Type uJ} {K : Type uK} {H : Type uH}
  (A : SequenceOperatorFamilies L (J := J) (K := K) (H := H))

/-- **Actual original operator families pull back along the source functor.**
For F:D→C, use aᵢ(FX),bᵢ(FX),cᵢ(FX), the original selectors, and
original row squares at F(X). Source squares are A.mapᵢ(F.map u), so
this structural data retains operator order and independent source/index worlds.
No common-kernel, quotient map or connecting-map result is inserted as a field.

Source: derived here.
-/
def reindex (F : D ⥤ C) : SequenceOperatorFamilies (F ⋙ L)
    (J := J) (K := K) (H := H) where
  a X := A.a (F.obj X)
  b X := A.b (F.obj X)
  c X := A.c (F.obj X)
  r := A.r
  s := A.s
  row_f X := A.row_f (F.obj X)
  row_g X := A.row_g (F.obj X)
  map_a u := A.map_a (F.map u)
  map_b u := A.map_b (F.map u)
  map_c u := A.map_c (F.map u)

/-- **The reindexed actual first common kernel is the original first kernel at F(X).**
For X∈D, the family consists of the same original operators A.a(FX,j).
Its native infimum of kernels is therefore the unchanged original K₁(FX),
without any target functor or tensor preservation assertion.

Source: derived here.
-/
theorem reindex_first_kernel (F : D ⥤ C) (X : D) :
    (A.reindex F).compatibleKernels.K₁ X = A.compatibleKernels.K₁ (F.obj X) := rfl

/-- **The reindexed actual middle common kernel is the original middle kernel at F(X).**
For X, keep the same middle operator index type and the original maps
A.b(FX,k). The native simultaneous-kernel submodule is the actual original
K₂(FX); source pullback does not transport it through a nonexact coefficient functor.

Source: derived here.
-/
theorem reindex_middle_kernel (F : D ⥤ C) (X : D) :
    (A.reindex F).compatibleKernels.K₂ X = A.compatibleKernels.K₂ (F.obj X) := rfl

/-- **The reindexed actual final common kernel is the original final kernel at F(X).**
For X, all final operators and index worlds are retained. Their native
common kernel agrees with original K₃(FX), so the existing quotient and
restricted maps have their original final endpoints, with no expected isomorphism.

Source: derived here.
-/
theorem reindex_last_kernel (F : D ⥤ C) (X : D) :
    (A.reindex F).compatibleKernels.K₃ X = A.compatibleKernels.K₃ (F.obj X) := rfl

variable {F G : D ⥤ C} (η : F ⟶ G)

/-- **Actual source components intertwine the reindexed first operator families.**
For η:F→G, the original first source square A.map_a(ηX,j) says that
L.map(ηX).τ₁ intertwines each original first operator at F(X),G(X).
It derives the first coefficient-family square with identity index selector,
without a new kernel-invariance or coefficient transformation premise.

Source: derived here.
-/
theorem source_first_operator_square (X : D) (j : J) :
    (L.map (η.app X)).τ₁.hom.comp ((A.reindex F).a X j) =
      ((A.reindex G).a X j).comp (L.map (η.app X)).τ₁.hom :=
  A.map_a (η.app X) j

/-- **Actual source components intertwine the reindexed middle operator families.**
For η and X,k, original A.map_b(ηX,k) is precisely the middle native
coefficient-family equation on the unchanged module L(FX).X₂. The actual
identity selector preserves the full original family and its kernel-containment direction.

Source: derived here.
-/
theorem source_middle_operator_square (X : D) (k : K) :
    (L.map (η.app X)).τ₂.hom.comp ((A.reindex F).b X k) =
      ((A.reindex G).b X k).comp (L.map (η.app X)).τ₂.hom :=
  A.map_b (η.app X) k

/-- **Actual source components intertwine the reindexed final operator families.**
For η and X,h, original A.map_c(ηX,h) supplies the final selected
coefficient-family square. It earns compatible final-kernel containment and
requires no final lifting, expected quotient exactness or new boundary model.

Source: derived here.
-/
theorem source_last_operator_square (X : D) (h : H) :
    (L.map (η.app X)).τ₃.hom.comp ((A.reindex F).c X h) =
      ((A.reindex G).c X h).comp (L.map (η.app X)).τ₃.hom :=
  A.map_c (η.app X) h

end CategoryTheory.ShortComplex.SequenceOperatorFamilies
