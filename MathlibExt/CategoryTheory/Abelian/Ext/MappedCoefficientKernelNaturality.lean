/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MappedCoefficientCycleSquares

/-!
# Original-square naturality of actual homology-kernel subquotients

An original commuting complex square transports killed cycles by its actual
source-cycle map. The original target square proves target-boundary membership,
and source boundary containment is earned before native quotient mapping.
The resulting relative quotient map commutes with both the actual linear kernel
chart and the native categorical kernel map.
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

/-- **An original complex square transports the actual killed-cycle preimage.**
For original `b,b',u,v,r,m`, the map `Z_0(b)→Z_0(b')` is the actual source cycle
map `Z(u)`, whose killed-target-boundary condition is earned from the original square.

Source: actual original cycle square and target-boundary transport.
-/
def coefficientKilledCycleSquareMap :
    coefficientKilledCycles r b m →ₗ[A] coefficientKilledCycles r b' m :=
  LinearMap.codRestrict _
    ((coefficientCycleMap r u m).hom.comp (coefficientKilledCycles r b m).subtype)
    (fun z => by
      change (coefficientCycleMap r b' m).hom ((coefficientCycleMap r u m).hom z.val) ∈
        coefficientBoundaries r T' m
      have hs := congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
        ModuleCat.of A (coefficientCycles r T' m) => f.hom z.val)
        (coefficientCycleMap_square r m b b' u v h)
      rw [← hs]
      exact coefficientCycleMap_boundaries r v m _ z.property)

/-- **The actual killed-cycle square map preserves the original relative boundary predicate.**
For original `b,b',u,v,r,m` and `z∈B_0(b)`, its actual source-cycle image belongs
to `B_0(b')`, using the original boundary transport under `u`.

Source: the original source boundary containment, before any relative quotient map.
-/
theorem coefficientKilledCycleSquareMap_boundary
    (z : coefficientKilledCycles r b m) (hz : z ∈ coefficientKilledBoundaries r b m) :
    coefficientKilledCycleSquareMap r m b b' u v h z ∈ coefficientKilledBoundaries r b' m := by
  change (coefficientCycleMap r u m).hom z.val ∈ coefficientBoundaries r S' m
  exact coefficientCycleMap_boundaries r u m z.val hz

/-- **The original complex square descends to the actual homology-kernel relative quotients.**
For original `b,b',u,v,r,m`, the linear map
`Z_0(b)/B_0(b)→Z_0(b')/B_0(b')` is native quotient mapping on the actual killed-cycle map.

Source: earned relative boundary containment and native `Submodule.mapQ`.
-/
def coefficientKernelQuotientSquareMap :
    (coefficientKilledCycles r b m ⧸ coefficientKilledBoundaries r b m) →ₗ[A]
      (coefficientKilledCycles r b' m ⧸ coefficientKilledBoundaries r b' m) :=
  (coefficientKilledBoundaries r b m).mapQ (coefficientKilledBoundaries r b' m)
    (coefficientKilledCycleSquareMap r m b b' u v h)
    (fun z hz => coefficientKilledCycleSquareMap_boundary r m b b' u v h z hz)

/-- **The actual kernel relative-quotient map retains each original killed-cycle representative.**
For original square data and `z∈Z_0(b)`, its image is the quotient class of the
actual source cycle image under `u`.

Source: native quotient representative equation for the earned killed-cycle map.
-/
theorem coefficientKernelQuotientSquareMap_mk (z : coefficientKilledCycles r b m) :
    coefficientKernelQuotientSquareMap r m b b' u v h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (coefficientKilledCycleSquareMap r m b b' u v h z) := rfl

/-- **The actual kernel relative-quotient map commutes with the original native homology vector.**
For original square data and quotient vector `z`, its target kernel-chart vector
is the actual `H(u)` image of its source kernel-chart vector.

Source: earned quotient representatives and original source cycle-class naturality.
-/
theorem coefficientKernelQuotientSquareMap_naturality
    (z : coefficientKilledCycles r b m ⧸ coefficientKilledBoundaries r b m) :
    (coefficientHomologyKernelEquiv r b' m
        (coefficientKernelQuotientSquareMap r m b b' u v h z)).val =
      ((coefficientHomologyFunctor r m).map u).hom
        (coefficientHomologyKernelEquiv r b m z).val := by
  refine Quotient.inductionOn' z ?_
  intro x
  rw [coefficientKernelQuotientSquareMap_mk, coefficientHomologyKernelEquiv_mk,
    coefficientHomologyKernelEquiv_mk]
  change (coefficientCycleClass r S' m).hom ((coefficientCycleMap r u m).hom x.val) =
    ((coefficientHomologyFunctor r m).map u).hom ((coefficientCycleClass r S m).hom x.val)
  exact (congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
    (coefficientHomologyFunctor r m).obj S' => f.hom x.val)
    (coefficientCycleClass_naturality r u m)).symm

/-- **The actual kernel subquotient chart is natural for the native categorical kernel map.**
For original square data, the relative quotient map followed by its earned target
kernel chart equals the source chart followed by native `kernel.map` on the original
homology square. No kernel comparison isomorphism is assumed.

Source: actual linear kernel vectors, native kernel inclusion and original-square homology.
-/
theorem coefficientHomologyKernelIso_naturality :
    ModuleCat.ofHom (coefficientKernelQuotientSquareMap r m b b' u v h) ≫
        (coefficientHomologyKernelIso r b' m).hom =
      (coefficientHomologyKernelIso r b m).hom ≫
        kernel.map ((coefficientHomologyFunctor r m).map b)
          ((coefficientHomologyFunctor r m).map b')
          ((coefficientHomologyFunctor r m).map u) ((coefficientHomologyFunctor r m).map v)
          (coefficientHomologyMap_square r m b b' u v h) := by
  apply (cancel_mono (kernel.ι ((coefficientHomologyFunctor r m).map b'))).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (kernel.ι ((coefficientHomologyFunctor r m).map b')).hom
      ((coefficientHomologyKernelIso r b' m).hom.hom
        (coefficientKernelQuotientSquareMap r m b b' u v h z)) =
    ((coefficientHomologyFunctor r m).map u).hom
      ((kernel.ι ((coefficientHomologyFunctor r m).map b)).hom
        ((coefficientHomologyKernelIso r b m).hom.hom z))
  rw [coefficientHomologyKernelIso_inclusion, coefficientHomologyKernelIso_inclusion]
  exact coefficientKernelQuotientSquareMap_naturality r m b b' u v h z

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
