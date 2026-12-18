/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneClassCoordinates

/-!
# Residual lifts and their actual obstruction-coordinate corrections

A projective testing object lifts every morphism to the residual first-derived
image through its actual epic image projection. Two lifts of the same residual
morphism differ by an annihilator class. For an original short exact sequence,
that difference has a unique coordinate in the original mapped cokernel.

Native projective lifts are choices. Source and coefficient transport need not
preserve a chosen lift. The discrepancy is an actual, uniquely determined
obstruction coordinate; its vanishing detects agreement of the chosen lifts.
No expected lift or comparison map is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- **Projective testing objects lift actual residual morphisms.** For
\(T\in D\) projective and \(w:T\to\operatorname{im}(R^1F(S.f))\), the native
projective factorization gives \(v:T\to R^1F(S.X_1)\) above \(w\).
The original \(S\) is arbitrary and the displayed native contexts are retained.

Source: derived here. -/
def rightDerivedOneResidualLift (S : ShortComplex C) {T : D} [Projective T]
    (w : T ⟶ image ((F.rightDerived 1).map S.f)) :
    T ⟶ (F.rightDerived 1).obj S.X₁ :=
  Projective.factorThru w (factorThruImage ((F.rightDerived 1).map S.f))

/-- **The native lift has its required residual projection.** For the same
projective \(T\) and actual \(w\), the lifted morphism composes with the native
image projection to \(w\). No short-exactness premise is required for \(S\).

Source: derived here. -/
theorem rightDerivedOneResidualLift_projection (S : ShortComplex C)
    {T : D} [Projective T] (w : T ⟶ image ((F.rightDerived 1).map S.f)) :
    F.rightDerivedOneResidualLift S w ≫ factorThruImage ((F.rightDerived 1).map S.f) = w :=
  Projective.factorThru_comp _ _

/-- **Equal residual projections give an actual annihilator difference.** For
\(v,v':T\to R^1F(S.X_1)\) with the same native residual projection,
\(v-v'\) is a class annihilated by \(R^1F(S.f)\). This uses the actual image
factorization and applies to arbitrary \(S,T\) in the displayed contexts.

Source: derived here. -/
def rightDerivedOneResidualDifferenceClass (S : ShortComplex C) {T : D}
    (v v' : T ⟶ (F.rightDerived 1).obj S.X₁)
    (h : v ≫ factorThruImage ((F.rightDerived 1).map S.f) =
      v' ≫ factorThruImage ((F.rightDerived 1).map S.f)) :
    F.rightDerivedOneKernelClasses S T :=
  ⟨v - v', by
    change (v - v') ≫ (F.rightDerived 1).map S.f = 0
    rw [← image.fac ((F.rightDerived 1).map S.f), ← Category.assoc,
      Preadditive.sub_comp, h, sub_self, zero_comp]⟩

/-- **Equal residual lifts have unique original cokernel coordinates.** For
original short exact \(S\) and actual \(v,v'\) with equal residual projections,
their difference has a canonical coordinate \(q:T\to\operatorname{coker}(Fg)\).
The testing object need not be projective for this difference comparison.
All displayed native and left-exact contexts are retained.

Source: derived here. -/
def rightDerivedOneResidualDifferenceCoordinate (S : ShortComplex C)
    (hS : S.ShortExact) {T : D} (v v' : T ⟶ (F.rightDerived 1).obj S.X₁)
    (h : v ≫ factorThruImage ((F.rightDerived 1).map S.f) =
      v' ≫ factorThruImage ((F.rightDerived 1).map S.f)) :
    T ⟶ cokernel (F.map S.g) :=
  (F.rightDerivedOneClassLinearEquiv S hS T).symm
    (F.rightDerivedOneResidualDifferenceClass S v v' h)

/-- **The difference coordinate has the original obstruction projection.**
For the same original short exact \(S\) and equal-residual \(v,v'\), its
composition with the published obstruction inclusion is exactly \(v-v'\).
The category and functor contexts are the displayed ones.

Source: derived here. -/
theorem rightDerivedOneResidualDifferenceCoordinate_inclusion (S : ShortComplex C)
    (hS : S.ShortExact) {T : D} (v v' : T ⟶ (F.rightDerived 1).obj S.X₁)
    (h : v ≫ factorThruImage ((F.rightDerived 1).map S.f) =
      v' ≫ factorThruImage ((F.rightDerived 1).map S.f)) :
    F.rightDerivedOneResidualDifferenceCoordinate S hS v v' h ≫
      F.rightDerivedOneObstructionInclusion S hS = v - v' := by
  exact congrArg Subtype.val ((F.rightDerivedOneClassLinearEquiv S hS T).apply_symm_apply
    (F.rightDerivedOneResidualDifferenceClass S v v' h))

/-- **The original obstruction coordinate uniquely compares equal residual lifts.**
For original short exact \(S\), every \(q:T\to\operatorname{coker}(Fg)\) with
\(\operatorname{obs}_{F,S}\circ q=v-v'\) equals the constructed difference coordinate.
This uses the actual monic obstruction inclusion, with all displayed contexts retained.

Source: derived here. -/
theorem rightDerivedOneResidualDifferenceCoordinate_unique (S : ShortComplex C)
    (hS : S.ShortExact) {T : D} (v v' : T ⟶ (F.rightDerived 1).obj S.X₁)
    (h : v ≫ factorThruImage ((F.rightDerived 1).map S.f) =
      v' ≫ factorThruImage ((F.rightDerived 1).map S.f))
    (q : T ⟶ cokernel (F.map S.g))
    (hq : q ≫ F.rightDerivedOneObstructionInclusion S hS = v - v') :
    q = F.rightDerivedOneResidualDifferenceCoordinate S hS v v' h := by
  apply (cancel_mono (F.rightDerivedOneObstructionInclusion S hS)).mp
  rw [hq, rightDerivedOneResidualDifferenceCoordinate_inclusion]

variable {F} {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G]

/-- **Coefficient transport preserves the actual residual projection of a lift.**
For \(\alpha:F\Rightarrow G\), projective \(T\), and actual \(w\), the
transported native \(F\)-lift projects to \(\operatorname{im}(R^1\alpha)\circ w\).
This follows from the published image-coefficient square, without assuming
naturality of the chosen projective factorization. The original \(S\) is arbitrary.

Source: derived here. -/
theorem rightDerivedOneResidualLift_coefficient_projection (α : F ⟶ G)
    (S : ShortComplex C) {T : D} [Projective T]
    (w : T ⟶ image ((F.rightDerived 1).map S.f)) :
    (F.rightDerivedOneResidualLift S w ≫ (NatTrans.rightDerived α 1).app S.X₁) ≫
        factorThruImage ((G.rightDerived 1).map S.f) =
      w ≫ rightDerivedOneObstructionImageCoefficient α S := by
  rw [Category.assoc, ← rightDerivedOneObstructionImageCoefficient_projection,
    ← Category.assoc, rightDerivedOneResidualLift_projection]

/-- **The discrepancy of chosen coefficient lifts is an actual obstruction map.**
For original short exact \(S\), projective \(T\), actual \(\alpha:F\Rightarrow G\)
and \(w\), compare the chosen \(G\)-lift with the transported chosen \(F\)-lift.
Their unique difference coordinate lies in
\(\operatorname{Hom}(T,\operatorname{coker}(Gg))\). Both functors have the displayed contexts.

Source: derived here. -/
def rightDerivedOneResidualCoefficientCorrection (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) {T : D} [Projective T]
    (w : T ⟶ image ((F.rightDerived 1).map S.f)) : T ⟶ cokernel (G.map S.g) :=
  G.rightDerivedOneResidualDifferenceCoordinate S hS
    (G.rightDerivedOneResidualLift S (w ≫ rightDerivedOneObstructionImageCoefficient α S))
    (F.rightDerivedOneResidualLift S w ≫ (NatTrans.rightDerived α 1).app S.X₁)
    (by rw [rightDerivedOneResidualLift_projection,
      rightDerivedOneResidualLift_coefficient_projection])

/-- **The actual coefficient correction compares the two chosen lifts.**
For original short exact \(S\), actual \(\alpha\), projective \(T\) and \(w\),
the transported \(F\)-lift plus the obstruction projection of its correction is
exactly the chosen \(G\)-lift. The displayed native contexts are retained.

Source: derived here. -/
theorem rightDerivedOneResidualCoefficientCorrection_comparison (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) {T : D} [Projective T]
    (w : T ⟶ image ((F.rightDerived 1).map S.f)) :
    F.rightDerivedOneResidualLift S w ≫ (NatTrans.rightDerived α 1).app S.X₁ +
        rightDerivedOneResidualCoefficientCorrection α S hS w ≫
          G.rightDerivedOneObstructionInclusion S hS =
      G.rightDerivedOneResidualLift S (w ≫ rightDerivedOneObstructionImageCoefficient α S) := by
  rw [rightDerivedOneResidualCoefficientCorrection,
    rightDerivedOneResidualDifferenceCoordinate_inclusion, add_comm, sub_add_cancel]

/-- **A coefficient correction vanishes exactly when the chosen lifts agree.**
For original short exact \(S\), actual \(\alpha:F\Rightarrow G\), projective \(T\)
and residual \(w\), the constructed correction is zero if and only if the
transported \(F\)-lift is the chosen \(G\)-lift. The obstruction inclusion is
monic, and the displayed native contexts are retained.

Source: derived here. -/
theorem rightDerivedOneResidualCoefficientCorrection_zero_iff (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) {T : D} [Projective T]
    (w : T ⟶ image ((F.rightDerived 1).map S.f)) :
    rightDerivedOneResidualCoefficientCorrection α S hS w = 0 ↔
      G.rightDerivedOneResidualLift S (w ≫ rightDerivedOneObstructionImageCoefficient α S) =
        F.rightDerivedOneResidualLift S w ≫ (NatTrans.rightDerived α 1).app S.X₁ := by
  constructor
  · intro h
    have hc := rightDerivedOneResidualCoefficientCorrection_comparison α S hS w
    rw [h, zero_comp, add_zero] at hc
    exact hc.symm
  · intro h
    apply (cancel_mono (G.rightDerivedOneObstructionInclusion S hS)).mp
    rw [rightDerivedOneResidualCoefficientCorrection,
      rightDerivedOneResidualDifferenceCoordinate_inclusion, h, sub_self, zero_comp]

/-- **Source transport preserves the residual projection of the chosen lift.**
For original \(\phi:S\to S'\), projective \(T\), and actual \(w\), the
transported \(S\)-lift projects to the original image map composed with \(w\).
This uses the published natural residual-image projection in the displayed contexts.

Source: derived here. -/
theorem rightDerivedOneResidualLift_source_projection (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] {S S' : ShortComplex C} (φ : S ⟶ S')
    {T : D} [Projective T] (w : T ⟶ image ((F.rightDerived 1).map S.f)) :
    (F.rightDerivedOneResidualLift S w ≫ (F.rightDerived 1).map φ.τ₁) ≫
        factorThruImage ((F.rightDerived 1).map S'.f) =
      w ≫ F.rightDerivedOneResidualImageFunctor.map φ := by
  rw [Category.assoc, F.rightDerivedOneResidualImageProjection.naturality φ,
    ← Category.assoc, rightDerivedOneResidualLift_projection]

/-- **The discrepancy of chosen source lifts has an original obstruction coordinate.**
For actual \(\phi:S\to S'\), original short exact \(S'\), projective \(T\),
and actual residual \(w\), the chosen \(S'\)-lift and transported \(S\)-lift
have a canonical difference in \(\operatorname{Hom}(T,\operatorname{coker}(FS'.g))\).
No short-exactness premise on \(S\) is needed; all displayed contexts are retained.

Source: derived here. -/
def rightDerivedOneResidualSourceCorrection (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] {S S' : ShortComplex C} (φ : S ⟶ S')
    (hS' : S'.ShortExact) {T : D} [Projective T]
    (w : T ⟶ image ((F.rightDerived 1).map S.f)) : T ⟶ cokernel (F.map S'.g) :=
  F.rightDerivedOneResidualDifferenceCoordinate S' hS'
    (F.rightDerivedOneResidualLift S' (w ≫ F.rightDerivedOneResidualImageFunctor.map φ))
    (F.rightDerivedOneResidualLift S w ≫ (F.rightDerived 1).map φ.τ₁)
    (by rw [rightDerivedOneResidualLift_projection, rightDerivedOneResidualLift_source_projection])

/-- **The actual source correction compares the chosen lifts.** For the same
\(\phi:S\to S'\), original short exact \(S'\), projective \(T\) and \(w\),
the transported \(S\)-lift plus the obstruction projection of the source
correction is the chosen \(S'\)-lift. The displayed native contexts are retained.

Source: derived here. -/
theorem rightDerivedOneResidualSourceCorrection_comparison (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] {S S' : ShortComplex C} (φ : S ⟶ S')
    (hS' : S'.ShortExact) {T : D} [Projective T]
    (w : T ⟶ image ((F.rightDerived 1).map S.f)) :
    F.rightDerivedOneResidualLift S w ≫ (F.rightDerived 1).map φ.τ₁ +
        F.rightDerivedOneResidualSourceCorrection φ hS' w ≫
          F.rightDerivedOneObstructionInclusion S' hS' =
      F.rightDerivedOneResidualLift S' (w ≫ F.rightDerivedOneResidualImageFunctor.map φ) := by
  rw [rightDerivedOneResidualSourceCorrection,
    rightDerivedOneResidualDifferenceCoordinate_inclusion, add_comm, sub_add_cancel]

/-- **A source correction vanishes exactly when the chosen lifts agree.**
For actual \(\phi:S\to S'\), original short exact \(S'\), projective \(T\)
and residual \(w\), the constructed source correction is zero precisely when
the transported \(S\)-lift is the chosen \(S'\)-lift. The original obstruction
inclusion is monic, with all displayed native contexts retained.

Source: derived here. -/
theorem rightDerivedOneResidualSourceCorrection_zero_iff (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] {S S' : ShortComplex C} (φ : S ⟶ S')
    (hS' : S'.ShortExact) {T : D} [Projective T]
    (w : T ⟶ image ((F.rightDerived 1).map S.f)) :
    F.rightDerivedOneResidualSourceCorrection φ hS' w = 0 ↔
      F.rightDerivedOneResidualLift S' (w ≫ F.rightDerivedOneResidualImageFunctor.map φ) =
        F.rightDerivedOneResidualLift S w ≫ (F.rightDerived 1).map φ.τ₁ := by
  constructor
  · intro h
    have hc := F.rightDerivedOneResidualSourceCorrection_comparison φ hS' w
    rw [h, zero_comp, add_zero] at hc
    exact hc.symm
  · intro h
    apply (cancel_mono (F.rightDerivedOneObstructionInclusion S' hS')).mp
    rw [rightDerivedOneResidualSourceCorrection,
      rightDerivedOneResidualDifferenceCoordinate_inclusion, h, sub_self, zero_comp]

end CategoryTheory.Functor
