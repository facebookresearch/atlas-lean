/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneObstructionNaturality

/-!
# Original connecting witnesses and unique first-derived obstruction lifts

For an original short exact \(S\), the actual native connecting map factors
through the original obstruction inclusion. Hence its vanishing on any
original input map is detected by the original cokernel projection of \(Fg\).

The actual kernel comparison identifies
\(\operatorname{coker}(Fg)\cong\ker(R^1F(f))\). Every morphism into \(R^1F(X)\)
annihilated by \(R^1F(f)\) therefore has a unique actual lift through the
original obstruction inclusion. The lifts commute with source maps and
coefficient transformations. No projectivity or supplied lift is assumed.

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

/-- **The original cokernel projection detects connecting-map vanishing.**
For original short exact \(S\) and any \(t:T\to F(S.X_3)\),
\(\delta\circ t=0\) exactly when \(\pi_{Fg}\circ t=0\).
The actual obstruction inclusion is monic.

Source: derived here. -/
theorem rightDerivedOneConnecting_zero_iff_quotient_zero
    (S : ShortComplex C) (hS : S.ShortExact) {T : D} (t : T ⟶ F.obj S.X₃) :
    t ≫ F.nativeRightDerivedZeroConnecting S hS = 0 ↔
      t ≫ cokernel.π (F.map S.g) = 0 := by
  rw [← F.rightDerivedOneObstructionInclusion_projection S hS, ← Category.assoc]
  constructor
  · intro h
    apply (cancel_mono (F.rightDerivedOneObstructionInclusion S hS)).mp
    simpa only [zero_comp] using h
  · intro h
    rw [h, zero_comp]

/-- **The native first-derived kernel gives the actual obstruction lift.**
For original short exact \(S\), \(v:T\to R^1F(S.X_1)\) with
\(R^1F(f)\circ v=0\), the native kernel lift and actual obstruction-kernel
isomorphism construct \(T\to\operatorname{coker}(Fg)\).

Source: derived here. -/
def rightDerivedOneObstructionFactor (S : ShortComplex C) (hS : S.ShortExact)
    {T : D} (v : T ⟶ (F.rightDerived 1).obj S.X₁)
    (hv : v ≫ (F.rightDerived 1).map S.f = 0) :
    T ⟶ cokernel (F.map S.g) :=
  kernel.lift _ v hv ≫ (F.rightDerivedOneObstructionKernelIso S hS).inv

/-- **The actual obstruction lift recovers its original first-derived map.**
For the same \(S,v,hv\), its composite with the original obstruction
inclusion is exactly \(v\).

Source: derived here. -/
@[reassoc]
theorem rightDerivedOneObstructionFactor_inclusion
    (S : ShortComplex C) (hS : S.ShortExact) {T : D}
    (v : T ⟶ (F.rightDerived 1).obj S.X₁)
    (hv : v ≫ (F.rightDerived 1).map S.f = 0) :
    F.rightDerivedOneObstructionFactor S hS v hv ≫
        F.rightDerivedOneObstructionInclusion S hS = v := by
  rw [rightDerivedOneObstructionFactor,
    ← F.rightDerivedOneObstructionKernelIso_ι S hS, Category.assoc,
    ← Category.assoc (F.rightDerivedOneObstructionKernelIso S hS).inv,
    Iso.inv_hom_id, Category.id_comp, kernel.lift_ι]

/-- **The actual obstruction lift is unique.** For the same original
\(S,v,hv\), any map \(T\to\operatorname{coker}(Fg)\) with the specified
original inclusion composite equals the constructed native kernel lift.

Source: derived here. -/
theorem rightDerivedOneObstructionFactor_unique
    (S : ShortComplex C) (hS : S.ShortExact) {T : D}
    (v : T ⟶ (F.rightDerived 1).obj S.X₁)
    (hv : v ≫ (F.rightDerived 1).map S.f = 0)
    (q : T ⟶ cokernel (F.map S.g))
    (hq : q ≫ F.rightDerivedOneObstructionInclusion S hS = v) :
    q = F.rightDerivedOneObstructionFactor S hS v hv := by
  apply (cancel_mono (F.rightDerivedOneObstructionInclusion S hS)).mp
  rw [hq, rightDerivedOneObstructionFactor_inclusion]

/-- **The annihilated original first-derived map has a unique obstruction representative.**
For original short exact \(S\), every \(v\) annihilated by \(R^1F(f)\)
has a unique actual representative in \(\operatorname{coker}(Fg)\).
The given \(v\) and native inclusion are retained.

Source: derived here. -/
theorem existsUnique_rightDerivedOneObstructionFactor
    (S : ShortComplex C) (hS : S.ShortExact) {T : D}
    (v : T ⟶ (F.rightDerived 1).obj S.X₁)
    (hv : v ≫ (F.rightDerived 1).map S.f = 0) :
    ∃! q : T ⟶ cokernel (F.map S.g), q ≫ F.rightDerivedOneObstructionInclusion S hS = v :=
  ⟨F.rightDerivedOneObstructionFactor S hS v hv,
    F.rightDerivedOneObstructionFactor_inclusion S hS v hv,
    fun q hq => F.rightDerivedOneObstructionFactor_unique S hS v hv q hq⟩

private theorem mappedSource_factor_zero {S S' : ShortComplex C} (φ : S ⟶ S')
    {T : D} (v : T ⟶ (F.rightDerived 1).obj S.X₁)
    (hv : v ≫ (F.rightDerived 1).map S.f = 0) :
    (v ≫ (F.rightDerived 1).map φ.τ₁) ≫ (F.rightDerived 1).map S'.f = 0 := by
  rw [Category.assoc, ← map_comp, φ.comm₁₂, map_comp, ← Category.assoc, hv, zero_comp]

/-- **Original source maps preserve actual obstruction representatives.**
For original short exact \(S,S'\), \(\phi:S\to S'\), and annihilated \(v\),
the original mapped-cokernel map sends the constructed representative of \(v\)
to that of \(R^1F(\phi_1)\circ v\).

Source: derived here. -/
theorem rightDerivedOneObstructionFactor_source_naturality {S S' : ShortComplex C}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S')
    {T : D} (v : T ⟶ (F.rightDerived 1).obj S.X₁)
    (hv : v ≫ (F.rightDerived 1).map S.f = 0) :
    F.rightDerivedOneObstructionFactor S hS v hv ≫ F.nativeInjectiveCokernelMap φ =
      F.rightDerivedOneObstructionFactor S' hS' (v ≫ (F.rightDerived 1).map φ.τ₁)
        (by exact mappedSource_factor_zero F φ v hv) := by
  apply (cancel_mono (F.rightDerivedOneObstructionInclusion S' hS')).mp
  rw [Category.assoc, nativeInjectiveCokernelComparison_naturality, ← Category.assoc,
    rightDerivedOneObstructionFactor_inclusion, rightDerivedOneObstructionFactor_inclusion]

variable {F}
variable {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G]

private theorem mappedCoefficient_factor_zero (α : F ⟶ G) (S : ShortComplex C)
    {T : D} (v : T ⟶ (F.rightDerived 1).obj S.X₁)
    (hv : v ≫ (F.rightDerived 1).map S.f = 0) :
    (v ≫ (NatTrans.rightDerived α 1).app S.X₁) ≫ (G.rightDerived 1).map S.f = 0 := by
  rw [Category.assoc, ← (NatTrans.rightDerived α 1).naturality S.f,
    ← Category.assoc, hv, zero_comp]

/-- **Coefficient transformations preserve actual obstruction representatives.**
For the same original short exact \(S\), arbitrary \(\alpha:F\to G\), and
annihilated \(v\), the original coefficient cokernel map sends its
representative to that of \(R^1\alpha_{S.X_1}\circ v\).

Source: derived here. -/
theorem rightDerivedOneObstructionFactor_coefficient_naturality
    (α : F ⟶ G) (S : ShortComplex C) (hS : S.ShortExact)
    {T : D} (v : T ⟶ (F.rightDerived 1).obj S.X₁)
    (hv : v ≫ (F.rightDerived 1).map S.f = 0) :
    F.rightDerivedOneObstructionFactor S hS v hv ≫ nativeInjectiveCokernelCoefficient α S =
      G.rightDerivedOneObstructionFactor S hS (v ≫ (NatTrans.rightDerived α 1).app S.X₁)
        (by exact mappedCoefficient_factor_zero α S v hv) := by
  apply (cancel_mono (G.rightDerivedOneObstructionInclusion S hS)).mp
  rw [Category.assoc, nativeInjectiveCokernelComparison_coefficient, ← Category.assoc,
    rightDerivedOneObstructionFactor_inclusion, rightDerivedOneObstructionFactor_inclusion]

end CategoryTheory.Functor
