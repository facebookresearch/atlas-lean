/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonKernelMaps
public import MathlibExt.Algebra.Homology.HomologySequence.CutConnectingKernelNaturality

/-!
# Functoriality of degree-preserving cut obstructions

A commuting comparison square and a compatible map of ambient complexes
induce a map of the quotient-complex short exact sequences. The induced
map on their homology cokernels preserves the comparison-kernel injection.
The connecting-kernel charts determine this square through their kernel
inclusions, without a homology-isomorphism or vanishing premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.HomologySequence.ComparisonKernel.CutObstruction

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {S T S' T' : ShortComplex (HomologicalComplex C c)}
  {B B' : HomologicalComplex C c}

/-- The compatible ambient map gives the square of composite first-complex inclusions. -/
theorem cutComposite_square (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ')
    (u : T.X₁ ⟶ B) (u' : T'.X₁ ⟶ B') (ζ : B ⟶ B')
    (hu : u ≫ ζ = β.τ₁ ≫ u') :
    (φ.τ₁ ≫ u) ≫ ζ = α.τ₁ ≫ (φ'.τ₁ ≫ u') := by
  have h₁ : φ.τ₁ ≫ β.τ₁ = α.τ₁ ≫ φ'.τ₁ := by
    simpa only [ShortComplex.comp_τ₁] using congrArg (fun f => f.τ₁) h
  calc
    _ = φ.τ₁ ≫ (u ≫ ζ) := Category.assoc _ _ _
    _ = φ.τ₁ ≫ (β.τ₁ ≫ u') := congrArg (fun f => φ.τ₁ ≫ f) hu
    _ = (φ.τ₁ ≫ β.τ₁) ≫ u' := (Category.assoc _ _ _).symm
    _ = (α.τ₁ ≫ φ'.τ₁) ≫ u' := congrArg (fun f => f ≫ u') h₁
    _ = _ := Category.assoc _ _ _

/-- The cut map uses the ambient morphism and the induced cokernel morphism. -/
def cutSequenceMap (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ')
    (u : T.X₁ ⟶ B) (u' : T'.X₁ ⟶ B') (ζ : B ⟶ B')
    (hu : u ≫ ζ = β.τ₁ ≫ u') : cutSequence φ u ⟶ cutSequence φ' u' :=
  ShortComplex.homMk α.τ₁ ζ
    (cokernel.map (φ.τ₁ ≫ u) (φ'.τ₁ ≫ u') α.τ₁ ζ
      (cutComposite_square φ φ' α β h u u' ζ hu))
    (cutComposite_square φ φ' α β h u u' ζ hu).symm
    (cokernel.π_desc _ _ _).symm

@[simp]
theorem cutSequenceMap_τ₁ (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ')
    (u : T.X₁ ⟶ B) (u' : T'.X₁ ⟶ B') (ζ : B ⟶ B')
    (hu : u ≫ ζ = β.τ₁ ≫ u') :
    (cutSequenceMap φ φ' α β h u u' ζ hu).τ₁ = α.τ₁ := rfl

@[simp]
theorem cutSequenceMap_τ₂ (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ')
    (u : T.X₁ ⟶ B) (u' : T'.X₁ ⟶ B') (ζ : B ⟶ B')
    (hu : u ≫ ζ = β.τ₁ ≫ u') :
    (cutSequenceMap φ φ' α β h u u' ζ hu).τ₂ = ζ := rfl

/-- The induced map of homology cokernels is the map from the cut short-complex square. -/
def cutCokernelMap (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ')
    (u : T.X₁ ⟶ B) (u' : T'.X₁ ⟶ B') (ζ : B ⟶ B')
    (hu : u ≫ ζ = β.τ₁ ≫ u') (i : ι) :
    cokernelTerm (cutSequence φ u) i ⟶ cokernelTerm (cutSequence φ' u') i :=
  cokernelMap (cutSequenceMap φ φ' α β h u u' ζ hu) i

/-- The cut-cokernel map preserves the quotient projection in the same homology degree. -/
@[reassoc]
theorem cutCokernelMap_π (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ')
    (u : T.X₁ ⟶ B) (u' : T'.X₁ ⟶ B') (ζ : B ⟶ B')
    (hu : u ≫ ζ = β.τ₁ ≫ u') (i : ι) :
    cokernel.π (HomologicalComplex.homologyMap (cutSequence φ u).g i) ≫
        cutCokernelMap φ φ' α β h u u' ζ hu i =
      HomologicalComplex.homologyMap (cutSequenceMap φ φ' α β h u u' ζ hu).τ₃ i ≫
        cokernel.π (HomologicalComplex.homologyMap (cutSequence φ' u').g i) :=
  cokernelMap_π (cutSequenceMap φ φ' α β h u u' ζ hu) i

/-- Compatible comparison and ambient maps preserve the degree-preserving obstruction injection. -/
@[reassoc]
theorem extraKernelToCutCokernel_naturality (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ')
    (hS : S.ShortExact) (hT : T.ShortExact) (hS' : S'.ShortExact) (hT' : T'.ShortExact)
    (u : T.X₁ ⟶ B) (u' : T'.X₁ ⟶ B') (ζ : B ⟶ B')
    (hu : u ≫ ζ = β.τ₁ ≫ u') [Mono (φ.τ₁ ≫ u)] [Mono (φ'.τ₁ ≫ u')]
    (i j : ι) (hij : c.Rel i j) :
    extraKernelMap φ φ' α β h i ≫ extraKernelToCutCokernel φ' hS' hT' u' i j hij =
      extraKernelToCutCokernel φ hS hT u i j hij ≫
        cutCokernelMap φ φ' α β h u u' ζ hu i := by
  let E' := connectingDescKernelIso (cutSequence φ' u')
    (cutSequence_shortExact φ' u') i j hij
  apply (cancel_mono (E'.hom ≫
    kernel.ι (HomologicalComplex.homologyMap (φ'.τ₁ ≫ u') j))).1
  dsimp only [E']
  simp only [Category.assoc, extraKernelToCutCokernel_ι,
    extraKernelToCutCokernel_ι_assoc, cutCokernelMap,
    connectingDescKernelIso_naturality_assoc, firstInclusionKernelMap_ι,
    firstInclusionKernelMap_ι_assoc, extraKernelMap_reader, cutSequenceMap_τ₁]

end HomologicalComplex.HomologySequence.ComparisonKernel.CutObstruction
