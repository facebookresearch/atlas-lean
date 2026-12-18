/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MappedCoefficientKernelNaturality

/-!
# Original-square naturality of actual homology-cokernel cycle quotients

The original target cycle map carries target boundaries and source-cycle images
into the new target span, using the actual original commuting square. Native
quotient mapping therefore gives the cokernel-model map. The earned chart is
natural for the actual native categorical cokernel map, without a target chart
or a generic filtration map as input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y) (m : ℕ)
  {S T S' T' : ShortComplex (CoefficientObstructionDiagram C A)}
  (b : S ⟶ T) (b' : S' ⟶ T') (u : S ⟶ S') (v : T ⟶ T') (h : b ≫ v = u ≫ b')
include u h

/-- **An original complex square preserves the actual target boundary/image span.**
For original square data, `Z(v)` carries `B(T)+range Z(b)` into
`B(T')+range Z(b')`, by original boundary transport and the actual cycle square.

Source: original target-cycle boundary containment and earned original cycle-map square.
-/
theorem coefficientCokernelSpan_square :
    coefficientCokernelSpan r b m ≤
      (coefficientCokernelSpan r b' m).comap (coefficientCycleMap r v m).hom := by
  apply sup_le
  · intro z hz
    exact le_sup_left (coefficientCycleMap_boundaries r v m z hz)
  · rintro z ⟨x, rfl⟩
    have hs := congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
      ModuleCat.of A (coefficientCycles r T' m) => f.hom x)
      (coefficientCycleMap_square r m b b' u v h)
    change (coefficientCycleMap r v m).hom ((coefficientCycleMap r b m).hom x) ∈
      coefficientCokernelSpan r b' m
    rw [hs]
    exact le_sup_right ⟨(coefficientCycleMap r u m).hom x, rfl⟩

/-- **The original target cycle map descends to the actual cokernel-model quotient.**
For original square data, the map `Z(T)/W(b)→Z(T')/W(b')` is native quotient
mapping on the original `Z(v)`, with the proved target-span containment.

Source: actual original target cycle map and native `Submodule.mapQ`.
-/
def coefficientCokernelQuotientSquareMap :
    (coefficientCycles r T m ⧸ coefficientCokernelSpan r b m) →ₗ[A]
      (coefficientCycles r T' m ⧸ coefficientCokernelSpan r b' m) :=
  (coefficientCokernelSpan r b m).mapQ (coefficientCokernelSpan r b' m)
    (coefficientCycleMap r v m).hom (coefficientCokernelSpan_square r m b b' u v h)

/-- **The actual cokernel-model map retains each original target-cycle representative.**
For original square data and target cycle `z`, its quotient image is the class
of the actual original target-cycle map `Z(v)(z)`.

Source: the native quotient-map representative equation.
-/
theorem coefficientCokernelQuotientSquareMap_mk (z : coefficientCycles r T m) :
    coefficientCokernelQuotientSquareMap r m b b' u v h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ((coefficientCycleMap r v m).hom z) := rfl

/-- **The actual cycle-quotient cokernel chart is natural for the native categorical cokernel map.**
For original square data, the cycle-quotient map followed by the earned target
cokernel chart equals the source chart followed by native `cokernel.map` on the
actual original homology square.

Source: original target cycle-class naturality and native cokernel projection equations.
-/
theorem coefficientHomologyCokernelIso_naturality :
    ModuleCat.ofHom (coefficientCokernelQuotientSquareMap r m b b' u v h) ≫
        (coefficientHomologyCokernelIso r b' m).hom =
      (coefficientHomologyCokernelIso r b m).hom ≫
        cokernel.map ((coefficientHomologyFunctor r m).map b)
          ((coefficientHomologyFunctor r m).map b')
          ((coefficientHomologyFunctor r m).map u) ((coefficientHomologyFunctor r m).map v)
          (coefficientHomologyMap_square r m b b' u v h) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  refine Quotient.inductionOn' z ?_
  intro x
  change coefficientHomologyCokernelEquiv r b' m
      (coefficientCokernelQuotientSquareMap r m b b' u v h (Submodule.Quotient.mk x)) =
    (cokernel.map ((coefficientHomologyFunctor r m).map b)
      ((coefficientHomologyFunctor r m).map b')
      ((coefficientHomologyFunctor r m).map u) ((coefficientHomologyFunctor r m).map v)
      (coefficientHomologyMap_square r m b b' u v h)).hom
        (coefficientHomologyCokernelEquiv r b m (Submodule.Quotient.mk x))
  rw [coefficientCokernelQuotientSquareMap_mk, coefficientHomologyCokernelEquiv_mk,
    coefficientHomologyCokernelEquiv_mk]
  have hp : cokernel.π ((coefficientHomologyFunctor r m).map b) ≫
      cokernel.map ((coefficientHomologyFunctor r m).map b)
        ((coefficientHomologyFunctor r m).map b')
        ((coefficientHomologyFunctor r m).map u) ((coefficientHomologyFunctor r m).map v)
        (coefficientHomologyMap_square r m b b' u v h) =
    (coefficientHomologyFunctor r m).map v ≫
      cokernel.π ((coefficientHomologyFunctor r m).map b') := by simp [cokernel.map]
  have hp' := congrArg (fun f : (coefficientHomologyFunctor r m).obj T ⟶
    cokernel ((coefficientHomologyFunctor r m).map b') =>
      f.hom ((coefficientCycleClass r T m).hom x)) hp
  have hc := congrArg (fun f : ModuleCat.of A (coefficientCycles r T m) ⟶
    (coefficientHomologyFunctor r m).obj T' => f.hom x)
    (coefficientCycleClass_naturality r v m)
  exact (hp'.trans (congrArg (cokernel.π ((coefficientHomologyFunctor r m).map b')).hom hc)).symm

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
