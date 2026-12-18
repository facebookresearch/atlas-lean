/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologySourcePresentation
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyZeroCriterion

/-!
# Earned source cycle lifting and zero-homology transport

All hypotheses concern the actual three source module maps of the original
coefficient complex. Surjectivity on the first object and injectivity on the
middle object reflect original boundary membership. Surjectivity in the middle
and injectivity on the right earn cycle lifting. These two constructions reflect
and preserve zero coefficient homology without assuming a homology map outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y X' Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'}
  (a : RetractArrow f g) (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **Injectivity of the actual middle source module map gives injectivity on original cycles.**
For original `a,S,m`, if `Q(a)_{S.X₂}` is injective, so is
\(Z_{right}^m(S)\to Z_{left}^m(S)\). No homology-map injectivity is assumed.

Source: the proved actual source cycle-map middle-vector coordinate.
-/
theorem sourceCoefficientCycleMap_injective
    (h₂ : Function.Injective (sourceModuleMap a S.X₂ m).hom) :
    Function.Injective (sourceCoefficientCycleMap a S m).hom := by
  intro z z' h
  apply Subtype.ext
  apply h₂
  have h' := congrArg Subtype.val h
  rwa [sourceCoefficientCycleMap_val, sourceCoefficientCycleMap_val] at h'

/-- **The actual source cycle map carries original boundaries to original boundaries.**
For original `a,S,m` and `z∈B_{right}^m(S)`, its actual source image belongs to
\(B_{left}^m(S)\), using the original first-object source lift.

Source: the earned actual source first-map corestriction square.
-/
theorem sourceCoefficientCycleMap_boundary
    (z : coefficientCycles a.right S m) (hz : z ∈ coefficientBoundaries a.right S m) :
    (sourceCoefficientCycleMap a S m).hom z ∈ coefficientBoundaries a.left S m := by
  obtain ⟨x, rfl⟩ := hz
  refine ⟨(sourceModuleMap a S.X₁ m).hom x, ?_⟩
  exact (congrArg (fun f : coefficientObject a.right S.X₁ m ⟶
    ModuleCat.of A (coefficientCycles a.left S m) => f.hom x)
    (sourceCoefficientCycleMap_toCycles a S m)).symm

/-- **Original first-map surjectivity and middle-map injectivity reflect actual boundaries.**
For original `a,S,m`, if `Q(a)_{S.X₁}` is surjective and `Q(a)_{S.X₂}` injective,
then \(Z(a)(z)\in B_{left}^m(S)\iff z\in B_{right}^m(S)\).

Source: an actual first-object lift and injectivity on original middle cycle vectors.
-/
theorem sourceCoefficientCycleMap_boundary_iff
    (h₁ : Function.Surjective (sourceModuleMap a S.X₁ m).hom)
    (h₂ : Function.Injective (sourceModuleMap a S.X₂ m).hom)
    (z : coefficientCycles a.right S m) :
    (sourceCoefficientCycleMap a S m).hom z ∈ coefficientBoundaries a.left S m ↔
      z ∈ coefficientBoundaries a.right S m := by
  constructor
  · rintro ⟨x', hx'⟩
    obtain ⟨x, hx⟩ := h₁ x'
    refine ⟨x, ?_⟩
    apply sourceCoefficientCycleMap_injective a S m h₂
    have hb := congrArg (fun f : coefficientObject a.right S.X₁ m ⟶
      ModuleCat.of A (coefficientCycles a.left S m) => f.hom x)
      (sourceCoefficientCycleMap_toCycles a S m)
    change (sourceCoefficientCycleMap a S m).hom (coefficientToCycles a.right S m x) =
      coefficientToCycles a.left S m ((sourceModuleMap a S.X₁ m).hom x) at hb
    exact hb.trans ((congrArg (coefficientToCycles a.left S m) hx).trans hx')
  · exact sourceCoefficientCycleMap_boundary a S m z

/-- **Actual middle surjectivity and right injectivity earn original cycle lifting.**
For original `a,S,m`, if `Q(a)_{S.X₂}` is surjective and `Q(a)_{S.X₃}` injective,
every actual left-source cycle has an actual right-source cycle preimage.

Source: the original source/second-map square and injectivity on the right module object.
-/
theorem sourceCoefficientCycleMap_surjective
    (h₂ : Function.Surjective (sourceModuleMap a S.X₂ m).hom)
    (h₃ : Function.Injective (sourceModuleMap a S.X₃ m).hom) :
    Function.Surjective (sourceCoefficientCycleMap a S m).hom := by
  intro z'
  obtain ⟨z, hz⟩ := h₂ z'.val
  have hc : (coefficientMap a.right S.g m).hom z = 0 := by
    apply h₃
    have hn := congrArg (fun f : coefficientObject a.right S.X₂ m ⟶
      coefficientObject a.left S.X₃ m => f.hom z) (sourceModuleMap_naturality a S.g m)
    change (sourceModuleMap a S.X₃ m).hom ((coefficientMap a.right S.g m).hom z) =
      (coefficientMap a.left S.g m).hom ((sourceModuleMap a S.X₂ m).hom z) at hn
    rw [hn, hz, z'.property, map_zero]
  refine ⟨⟨z, hc⟩, ?_⟩
  apply Subtype.ext
  rw [sourceCoefficientCycleMap_val]
  exact hz

/-- **Actual first surjectivity and middle injectivity reflect zero source coefficient homology.**
For original `a,S,m` with those two original module-map properties,
\(H(Q_{left}^m(S))=0\) implies \(H(Q_{right}^m(S))=0\).
No injectivity of the homology comparison is a premise.

Source: earned original-boundary reflection and the actual cycle/boundary zero criterion.
-/
theorem sourceCoefficientHomology_zero_reflect
    (h₁ : Function.Surjective (sourceModuleMap a S.X₁ m).hom)
    (h₂ : Function.Injective (sourceModuleMap a S.X₂ m).hom)
    (h : IsZero ((coefficientHomologyFunctor a.left m).obj S)) :
    IsZero ((coefficientHomologyFunctor a.right m).obj S) := by
  apply (coefficientHomology_zero_iff_cycles_boundary a.right S m).mpr
  intro z
  apply (sourceCoefficientCycleMap_boundary_iff a S m h₁ h₂ z).mp
  exact (coefficientHomology_zero_iff_cycles_boundary a.left S m).mp h
    ((sourceCoefficientCycleMap a S m).hom z)

/-- **Actual middle surjectivity and right injectivity preserve zero source coefficient homology.**
For original `a,S,m` with those two original module-map properties,
\(H(Q_{right}^m(S))=0\) implies \(H(Q_{left}^m(S))=0\).
No surjectivity of the homology comparison is supplied.

Source: earned cycle lifting, actual boundary transport, and the native zero criterion.
-/
theorem sourceCoefficientHomology_zero_preserve
    (h₂ : Function.Surjective (sourceModuleMap a S.X₂ m).hom)
    (h₃ : Function.Injective (sourceModuleMap a S.X₃ m).hom)
    (h : IsZero ((coefficientHomologyFunctor a.right m).obj S)) :
    IsZero ((coefficientHomologyFunctor a.left m).obj S) := by
  apply (coefficientHomology_zero_iff_cycles_boundary a.left S m).mpr
  intro z'
  obtain ⟨z, rfl⟩ := sourceCoefficientCycleMap_surjective a S m h₂ h₃ z'
  exact sourceCoefficientCycleMap_boundary a S m z
    ((coefficientHomology_zero_iff_cycles_boundary a.right S m).mp h z)

/-- **Actual three-component source properties give a faithful zero-homology equivalence.**
For original `a,S,m`, first surjectivity, middle bijectivity, and right injectivity
give \(H(Q_{right}^m(S))=0\iff H(Q_{left}^m(S))=0\).

Source: the two earned original cycle/boundary transport arguments.
-/
theorem sourceCoefficientHomology_zero_iff
    (h₁ : Function.Surjective (sourceModuleMap a S.X₁ m).hom)
    (h₂ : Function.Bijective (sourceModuleMap a S.X₂ m).hom)
    (h₃ : Function.Injective (sourceModuleMap a S.X₃ m).hom) :
    IsZero ((coefficientHomologyFunctor a.right m).obj S) ↔
      IsZero ((coefficientHomologyFunctor a.left m).obj S) :=
  ⟨sourceCoefficientHomology_zero_preserve a S m h₂.2 h₃,
    sourceCoefficientHomology_zero_reflect a S m h₁ h₂.1⟩

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
