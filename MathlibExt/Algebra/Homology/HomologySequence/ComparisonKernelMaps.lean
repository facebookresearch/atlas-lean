/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonKernel

/-!
# Maps of comparison kernels

A commuting square between two morphisms of short complexes acts on the
kernels of their preceding homology-cokernel maps. The kernel
inclusions determine these maps, their identity and composition laws,
and the naturality of their connecting representatives.

The square consists of complex maps, without a homology-isomorphism
or a vanishing premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.HomologySequence.ComparisonKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {S T S' T' S'' T'' : ShortComplex (HomologicalComplex C c)}

/-- A square of short-complex maps gives the square of preceding cokernels. -/
theorem cokernelMap_square (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ') (i : ι) :
    cokernelMap φ i ≫ cokernelMap β i = cokernelMap α i ≫ cokernelMap φ' i := by
  calc
    _ = cokernelMap (φ ≫ β) i := (cokernelMap_comp φ β i).symm
    _ = cokernelMap (α ≫ φ') i := congrArg (fun f => cokernelMap f i) h
    _ = _ := cokernelMap_comp α φ' i

/-- The map on the kernel of the preceding cokernel comparison. -/
def extraKernelMap (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ') (i : ι) :
    extraKernel φ i ⟶ extraKernel φ' i :=
  kernel.map (cokernelMap φ i) (cokernelMap φ' i)
    (cokernelMap α i) (cokernelMap β i) (cokernelMap_square φ φ' α β h i)

/-- The kernel inclusion retains the map on preceding cokernels. -/
@[reassoc]
theorem extraKernelMap_ι (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ') (i : ι) :
    extraKernelMap φ φ' α β h i ≫ kernel.ι (cokernelMap φ' i) =
      kernel.ι (cokernelMap φ i) ≫ cokernelMap α i :=
  kernel.lift_ι _ _ _

/-- Identity squares act by the identity on the comparison kernel. -/
@[simp]
theorem extraKernelMap_id (φ : S ⟶ T) (i : ι) :
    extraKernelMap φ φ (𝟙 S) (𝟙 T)
      (by simp only [Category.comp_id, Category.id_comp]) i = 𝟙 (extraKernel φ i) := by
  apply (cancel_mono (kernel.ι (cokernelMap φ i))).1
  simp only [extraKernelMap_ι, cokernelMap_id, Category.comp_id, Category.id_comp]

/-- Composing the outer maps composes their commuting squares. -/
theorem comparisonSquare_comp (φ : S ⟶ T) (φ' : S' ⟶ T') (φ'' : S'' ⟶ T'')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ')
    (α' : S' ⟶ S'') (β' : T' ⟶ T'') (h' : φ' ≫ β' = α' ≫ φ'') :
    φ ≫ (β ≫ β') = (α ≫ α') ≫ φ'' := by
  calc
    _ = (φ ≫ β) ≫ β' := (Category.assoc φ β β').symm
    _ = (α ≫ φ') ≫ β' := congrArg (fun f => f ≫ β') h
    _ = α ≫ (φ' ≫ β') := Category.assoc α φ' β'
    _ = α ≫ (α' ≫ φ'') := congrArg (fun f => α ≫ f) h'
    _ = _ := (Category.assoc α α' φ'').symm

/-- Composition of commuting squares preserves the induced kernel maps. -/
@[reassoc]
theorem extraKernelMap_comp (φ : S ⟶ T) (φ' : S' ⟶ T') (φ'' : S'' ⟶ T'')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ')
    (α' : S' ⟶ S'') (β' : T' ⟶ T'') (h' : φ' ≫ β' = α' ≫ φ'') (i : ι) :
    extraKernelMap φ φ'' (α ≫ α') (β ≫ β')
        (comparisonSquare_comp φ φ' φ'' α β h α' β' h') i =
      extraKernelMap φ φ' α β h i ≫ extraKernelMap φ' φ'' α' β' h' i := by
  apply (cancel_mono (kernel.ι (cokernelMap φ'' i))).1
  simp only [Category.assoc, extraKernelMap_ι, extraKernelMap_ι_assoc,
    cokernelMap_comp]

/-- The comparison-kernel map preserves the connecting representative. -/
@[reassoc]
theorem extraKernelMap_reader (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ')
    (hS : S.ShortExact) (hS' : S'.ShortExact) (i j : ι) (hij : c.Rel i j) :
    extraKernelMap φ φ' α β h i ≫ extraKernelReader φ' hS' i j hij =
      extraKernelReader φ hS i j hij ≫ HomologicalComplex.homologyMap α.τ₁ j := by
  simp only [extraKernelReader, Category.assoc, extraKernelMap_ι_assoc,
    cokernelMap_connectingDesc]

/-- The first-term homology comparisons satisfy the same square. -/
theorem firstHomology_square (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ') (j : ι) :
    HomologicalComplex.homologyMap φ.τ₁ j ≫ HomologicalComplex.homologyMap β.τ₁ j =
      HomologicalComplex.homologyMap α.τ₁ j ≫ HomologicalComplex.homologyMap φ'.τ₁ j := by
  have h₁ : φ.τ₁ ≫ β.τ₁ = α.τ₁ ≫ φ'.τ₁ := by
    simpa only [ShortComplex.comp_τ₁] using congrArg (fun f => f.τ₁) h
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun f => HomologicalComplex.homologyMap f j) h₁

/-- The map between the kernels of the first-term homology comparisons. -/
def homologyComparisonKernelMap (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ') (j : ι) :
    kernel (HomologicalComplex.homologyMap φ.τ₁ j) ⟶
      kernel (HomologicalComplex.homologyMap φ'.τ₁ j) :=
  kernel.map _ _ (HomologicalComplex.homologyMap α.τ₁ j)
    (HomologicalComplex.homologyMap β.τ₁ j) (firstHomology_square φ φ' α β h j)

@[reassoc]
theorem homologyComparisonKernelMap_ι (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ') (j : ι) :
    homologyComparisonKernelMap φ φ' α β h j ≫
        kernel.ι (HomologicalComplex.homologyMap φ'.τ₁ j) =
      kernel.ι (HomologicalComplex.homologyMap φ.τ₁ j) ≫
        HomologicalComplex.homologyMap α.τ₁ j :=
  kernel.lift_ι _ _ _

/-- The monomorphism into first-term homology kernels is natural in a square. -/
@[reassoc]
theorem extraKernelToHomologyKernel_naturality (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ')
    (hS : S.ShortExact) (hT : T.ShortExact) (hS' : S'.ShortExact) (hT' : T'.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    extraKernelMap φ φ' α β h i ≫ extraKernelToHomologyKernel φ' hS' hT' i j hij =
      extraKernelToHomologyKernel φ hS hT i j hij ≫
        homologyComparisonKernelMap φ φ' α β h j := by
  apply (cancel_mono (kernel.ι (HomologicalComplex.homologyMap φ'.τ₁ j))).1
  simp only [Category.assoc, extraKernelToHomologyKernel_ι,
    extraKernelToHomologyKernel_ι_assoc, homologyComparisonKernelMap_ι,
    extraKernelMap_reader]

end HomologicalComplex.HomologySequence.ComparisonKernel
