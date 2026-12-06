/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicCohomologyProducts

/-!
# Motivic cohomology coefficient change

For the given coefficient complex system over a field with Nisnevich sheafification and
correspondence laws and additivity, coefficient change on reduced motivic cohomology sends
zero to zero. It commutes with transport along equal bidegrees in the given Nisnevich models.
-/

set_option autoImplicit false

public section

namespace MathlibExt.AlgebraicGeometry.ReducedMotivicCohomologyModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels PointedMotivicModels
open MotivicCohomologyProducts

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G} {S : TransferSheafificationModel D G}
  {T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E) (C := C) (A := A) (R := R)}
  {N : NisTensorSystem k}
  (B : CoefficientComplexSystem (D := D) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R) (S := S) T N)
  (F : ReducedFreeNisSystem k) (X : PointedSpaces (k := k))
  {V W : ModuleCat.{1} ℤ}

/-- **Coefficient change preserves zero.** In any bidegree of reduced motivic cohomology
for these models, a coefficient morphism sends the zero class to the zero class. -/
@[simp] theorem coefficientMap_zero (p q : ℤ) (a : V ⟶ W) :
    coefficientMap B F X p q a 0 = 0 := by
  simp [coefficientMap]

/-- **Coefficient change commutes with regrading.** In reduced motivic cohomology for these
models, transporting along equal degrees and weights commutes with any coefficient morphism. -/
theorem regrade_coefficientMap {p q p' q' : ℤ} (hp : p = p') (hq : q = q')
    (a : V ⟶ W) (u : ReducedCohomology B F X p q V) :
    regrade N (B := B) (R₁ := F) X W hp hq (coefficientMap B F X p q a u) =
      coefficientMap B F X p' q' a (regrade N (B := B) (R₁ := F) X V hp hq u) := by
  subst p'
  subst q'
  rfl

end MathlibExt.AlgebraicGeometry.ReducedMotivicCohomologyModels
