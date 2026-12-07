/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicBoundaryCoordinates

/-!
# Coefficient diagrams and lifts of connecting classes

A morphism of short exact coefficient sequences sends a quotient lift and
its lifted differential to lifts in the target sequence. Equivariance
commutes with the norm and generator difference. The induced maps on their
kernels therefore send the lifted cocycles to the corresponding target
cocycles.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) {X Y : ShortComplex (Rep k G)} (F : X ⟶ Y)

/-- A coefficient diagram sends a quotient lift to a quotient lift in the target sequence. -/
lemma mappedCoefficientLift (z : X.X₃) (y : X.X₂) (hy : X.g.hom y = z) :
    Y.g.hom (F.τ₂.hom y) = F.τ₃.hom z := by
  have h : F.τ₃.hom (X.g.hom y) = Y.g.hom (F.τ₂.hom y) :=
    congrArg (fun f : X.X₂ ⟶ Y.X₃ => f.hom y) F.comm₂₃
  rw [← h, hy]

/-- A coefficient diagram preserves the equation defining a lifted norm. -/
lemma mappedNormLift_condition (y : X.X₂) (a : X.X₁)
    (ha : X.f.hom a = (coefficientNorm X.X₂).hom y) :
    Y.f.hom (F.τ₁.hom a) = (coefficientNorm Y.X₂).hom (F.τ₂.hom y) := by
  have h : F.τ₂.hom (X.f.hom a) = Y.f.hom (F.τ₁.hom a) :=
    congrArg (fun f : X.X₁ ⟶ Y.X₂ => f.hom a) F.comm₁₂
  rw [← h, ha]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun f : ModuleCat.of k X.X₂.V ⟶ ModuleCat.of k Y.X₂.V => f.hom y)
      (coefficientNorm_comm F.τ₂)

/-- A coefficient diagram preserves the equation defining a lifted generator difference. -/
lemma mappedDifferenceLift_condition (y : X.X₂) (a : X.X₁)
    (ha : X.f.hom a = (coefficientDifference g X.X₂).hom y) :
    Y.f.hom (F.τ₁.hom a) = (coefficientDifference g Y.X₂).hom (F.τ₂.hom y) := by
  have h : F.τ₂.hom (X.f.hom a) = Y.f.hom (F.τ₁.hom a) :=
    congrArg (fun f : X.X₁ ⟶ Y.X₂ => f.hom a) F.comm₁₂
  rw [← h, ha]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun f : ModuleCat.of k X.X₂.V ⟶ ModuleCat.of k Y.X₂.V => f.hom y)
      (coefficientDifference_comm g F.τ₂)

/-- The induced map on generator-fixed coefficients preserves norm connecting cocycles. -/
lemma normConnectingCycle_diagram (hX : X.ShortExact) (hY : Y.ShortExact)
    (y : X.X₂) (a : X.X₁) (ha : X.f.hom a = (coefficientNorm X.X₂).hom y) :
    (evenCoefficientCyclesMap g F.τ₁).hom (normConnectingCycle g hX y a ha) =
      normConnectingCycle g hY (F.τ₂.hom y) (F.τ₁.hom a) (mappedNormLift_condition F y a ha) := by
  apply Subtype.ext
  exact evenCoefficientCyclesMap_apply _ _ _

/-- The induced map on norm kernels preserves difference connecting cocycles. -/
lemma differenceConnectingCycle_diagram (hX : X.ShortExact) (hY : Y.ShortExact)
    (y : X.X₂) (a : X.X₁) (ha : X.f.hom a = (coefficientDifference g X.X₂).hom y) :
    (oddCoefficientCyclesMap g F.τ₁).hom (differenceConnectingCycle g hX y a ha) =
      differenceConnectingCycle g hY (F.τ₂.hom y) (F.τ₁.hom a)
        (mappedDifferenceLift_condition g F y a ha) := by
  apply Subtype.ext
  exact oddCoefficientCyclesMap_apply _ _ _

end Rep.FiniteCyclicGroup
