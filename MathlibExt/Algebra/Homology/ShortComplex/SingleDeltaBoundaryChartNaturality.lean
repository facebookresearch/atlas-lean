/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaAllIntegerEndpointCharts
public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaBoundaryCoefficientNaturality

/-!
# Original source/coefficient squares in all-integer boundary coordinates

For an actual original sequence morphism and actual endpoint isomorphisms,
transport the first and third maps through the charts. Native source naturality
of the original boundary, composed explicitly with the actual endpoint charts,
gives the charted square. Actual derived-source coefficient precomposition
commutes with this square and preserves the original lifting obstruction.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
  {K Q K' Q' : C} (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q)
  (c₁ : T.X₁ ≅ K') (c₃ : T.X₃ ≅ Q')
  {P P' : DerivedCategory C} (n m : ℤ) (hnm : n + 1 = m)

/-- **An actual original sequence map intertwines charted boundaries at every integer degree.**
For φ:S→T and x:P→single(Q)[n], the charted third map is
b₃⁻¹;φ₃;c₃ and the first map is b₁⁻¹;φ₁;c₁. BoundaryS(x)
followed by the shifted first charted map equals boundaryT of the original
charted third image. Native source naturality is explicitly postcomposed with c₁.

Source: derived here.
-/
theorem singleDeltaBoundaryInCharts_naturality (φ : S ⟶ T)
    (x : P ⟶ ((singleFunctor C 0).obj Q)⟦n⟧) :
    singleDeltaBoundaryInCharts hS b₁ b₃ P n m hnm x ≫
        ((singleFunctor C 0).map (b₁.inv ≫ φ.τ₁ ≫ c₁.hom))⟦m⟧' =
      singleDeltaBoundaryInCharts hT c₁ c₃ P n m hnm
        (x ≫ ((singleFunctor C 0).map (b₃.inv ≫ φ.τ₃ ≫ c₃.hom))⟦n⟧') := by
  have hn := singleDeltaBoundary_naturality hS hT P n m hnm φ
    (x ≫ ((singleFunctor C 0).map b₃.inv)⟦n⟧')
  have ht := congrArg (fun f => f ≫ ((singleFunctor C 0).map c₁.hom)⟦m⟧') hn
  simpa [singleDeltaBoundaryInCharts, Functor.map_comp, Category.assoc,
    ← Functor.map_comp] using ht

/-- **Actual derived-source coefficient precomposition commutes with the charted boundary.**
For a:P'→P and x:P→single(Q)[n], chartedBoundaryP'(a;x)=a;chartedBoundaryP(x).
The native source coefficient square is postcomposed with the actual b₁ chart;
all original sequence, endpoint and integer-degree maps remain unchanged.

Source: derived here.
-/
theorem singleDeltaBoundaryInCharts_precomp (a : P' ⟶ P)
    (x : P ⟶ ((singleFunctor C 0).obj Q)⟦n⟧) :
    singleDeltaBoundaryInCharts hS b₁ b₃ P' n m hnm (a ≫ x) =
      a ≫ singleDeltaBoundaryInCharts hS b₁ b₃ P n m hnm x := by
  simp only [singleDeltaBoundaryInCharts, Category.assoc, singleDeltaBoundary_precomp]

/-- **Actual source and derived-source coefficient maps form one charted boundary square.**
For φ:S→T,a:P'→P and x in Q coordinates, use the same actual charted
third image followed by coefficient precomposition. Its boundary equals
a;boundaryS(x);single(b₁⁻¹;φ₁;c₁)[m]. This combines the original two
naturalities without extra exactness or an independently supplied square.

Source: derived here.
-/
theorem singleDeltaBoundaryInCharts_joint_source_precomp (φ : S ⟶ T) (a : P' ⟶ P)
    (x : P ⟶ ((singleFunctor C 0).obj Q)⟦n⟧) :
    singleDeltaBoundaryInCharts hT c₁ c₃ P' n m hnm
        (a ≫ x ≫ ((singleFunctor C 0).map (b₃.inv ≫ φ.τ₃ ≫ c₃.hom))⟦n⟧') =
      a ≫ singleDeltaBoundaryInCharts hS b₁ b₃ P n m hnm x ≫
        ((singleFunctor C 0).map (b₁.inv ≫ φ.τ₁ ≫ c₁.hom))⟦m⟧' := by
  rw [singleDeltaBoundaryInCharts_precomp,
    ← singleDeltaBoundaryInCharts_naturality hS hT b₁ b₃ c₁ c₃ n m hnm φ x]

/-- **Actual source-square maps preserve the charted original zero-boundary obstruction.**
For φ:S→T and x with chartedBoundaryS(x)=0, its charted third image has
zero chartedBoundaryT. The explicit native charted source square reduces
the target obstruction to zero; neither φ nor its charted components need be isomorphisms.

Source: derived here.
-/
theorem singleDeltaBoundaryInCharts_source_zero (φ : S ⟶ T)
    (x : P ⟶ ((singleFunctor C 0).obj Q)⟦n⟧)
    (hx : singleDeltaBoundaryInCharts hS b₁ b₃ P n m hnm x = 0) :
    singleDeltaBoundaryInCharts hT c₁ c₃ P n m hnm
        (x ≫ ((singleFunctor C 0).map (b₃.inv ≫ φ.τ₃ ≫ c₃.hom))⟦n⟧') = 0 := by
  rw [← singleDeltaBoundaryInCharts_naturality hS hT b₁ b₃ c₁ c₃ n m hnm φ x,
    hx, zero_comp]

/-- **An actual derived-source coefficient isomorphism reflects the charted zero boundary.**
For actual e:P'≅P and original x in Q coordinates, chartedBoundary(e.hom;x)
is zero iff chartedBoundary(x) is zero. Native coefficient naturality and
isomorphism cancellation retain the same original charted extension obstruction.

Source: derived here.
-/
theorem singleDeltaBoundaryInCharts_precomp_iso_zero_iff (e : P' ≅ P)
    (x : P ⟶ ((singleFunctor C 0).obj Q)⟦n⟧) :
    singleDeltaBoundaryInCharts hS b₁ b₃ P' n m hnm (e.hom ≫ x) = 0 ↔
      singleDeltaBoundaryInCharts hS b₁ b₃ P n m hnm x = 0 := by
  rw [singleDeltaBoundaryInCharts_precomp, ← cancel_epi e.hom, comp_zero]

end CategoryTheory.ShortComplex
