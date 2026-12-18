/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.ShapeCoefficientClassification
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Equiv.Defs

/-!
# Additive coherence of actual compatible shape coefficients

When the target category is preadditive, the edge-compatible coefficient families form
an actual additive subgroup. Their native component map is an additive homomorphism,
and the earned loop-free classification is an additive equivalence.

The original classification still needs only categories with zero morphisms; the extra
target preadditivity here is used specifically for the additive structures.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uI uC vC uD vD

namespace CategoryTheory.NatTrans

variable {ι : Type uI} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- Let independently universe-indexed `C` have zero morphisms and `D` be preadditive,
with functors `F,G : C ⥤ D`. For an arbitrary shape `c`, the actual families agreeing
along every edge form the additive subgroup
\(A_c=\{a:ι\to\mathrm{Nat}(F,G)\mid c.\mathrm{Rel}(i,j)\Rightarrow a_i=a_j\}\).
Zero, sums and negatives satisfy the same original edge equations.

Source: constructed here with the native additive-subgroup fields. -/
def compatibleShapeCoefficientSubgroup (c : ComplexShape ι) : AddSubgroup (ι → (F ⟶ G)) where
  carrier a := ∀ i j, c.Rel i j → a i = a j
  zero_mem' := by intro i j h; rfl
  add_mem' := by
    intro a b ha hb i j hij
    change a i + b i = a j + b j
    rw [ha i j hij, hb i j hij]
  neg_mem' := by
    intro a ha i j hij
    change -(a i) = -(a j)
    rw [ha i j hij]

/-- In independently universe-indexed `C` with zero morphisms and preadditive `D`, for
zero-preserving `F,G` and any shape `c`, the actual compatible-family transformation is
an additive homomorphism:
\(A_c\longrightarrow\mathrm{Nat}(H_F,H_G),\quad a\mapsto A_a\).
Its component at `K,i` is the original `(a_i)_(K^i)`; the zero/add laws follow from the
actual native component definitions, without a preservation-law assumption.

Source: constructed here from actual family maps and preadditive components. -/
def compatibleShapeCoefficientAddMonoidHom (c : ComplexShape ι) :
    ↥(compatibleShapeCoefficientSubgroup (F := F) (G := G) c) →+
      (F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) where
  toFun a := mapHomologicalComplexFamily c a.val a.property
  map_zero' := by ext K i; rfl
  map_add' := by intro a b; ext K i; rfl

/-- Let independently universe-indexed `C` have zero morphisms, `D` be preadditive, and
`F,G` preserve zero. For a loop-free shape `c`, the actual compatible-family classification
is an additive equivalence:
\(A_c\cong_+\mathrm{Nat}(H_F,H_G)\).
The inverse is the constructed constant-test coefficient family. The additive law is
proved by actual components; no expected equivalence or map-add result is an input.

Source: constructed here from the earned loop-free equivalence and actual additive map. -/
def compatibleShapeCoefficientAddEquiv (c : ComplexShape ι) (hloop : ∀ i, ¬ c.Rel i i) :
    ↥(compatibleShapeCoefficientSubgroup (F := F) (G := G) c) ≃+
      (F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) where
  toEquiv := mapHomologicalComplexFamilyEquiv c hloop
  map_add' := by
    intro a b
    exact (compatibleShapeCoefficientAddMonoidHom c).map_add a b

/-- In the preceding independent zero-morphism/preadditive setting with zero-preserving
`F,G`, loop-free shape `c`, actual compatible family `a` and complex `K`, the constructed
additive equivalence retains every original component:
\((E(a)_K)^i=(a_i)_{K^i}:F(K^i)\to G(K^i)\).

Source: derived here from the actual family-map definition. -/
theorem compatibleShapeCoefficientAddEquiv_component (c : ComplexShape ι)
    (hloop : ∀ i, ¬ c.Rel i i)
    (a : ↥(compatibleShapeCoefficientSubgroup (F := F) (G := G) c))
    (K : HomologicalComplex C c) (i : ι) :
    ((compatibleShapeCoefficientAddEquiv c hloop a).app K).f i = (a.val i).app (K.X i) := rfl

/-- In the same independently universe-indexed setting, for zero-preserving `F,G`,
loop-free shape `c` and an actual `θ : H_F ⟶ H_G`, the inverse additive equivalence has
its constructed original coefficient in every degree:
\((E^{-1}(\theta))_i=\mathrm{shapeCoefficient}(\theta,i):F\to G\).

Source: derived here from the actual constant-test inverse. -/
theorem compatibleShapeCoefficientAddEquiv_inverse_component (c : ComplexShape ι)
    (hloop : ∀ i, ¬ c.Rel i i)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) (i : ι) :
    ((compatibleShapeCoefficientAddEquiv c hloop).symm θ).val i = shapeCoefficient c θ i := rfl

end CategoryTheory.NatTrans
