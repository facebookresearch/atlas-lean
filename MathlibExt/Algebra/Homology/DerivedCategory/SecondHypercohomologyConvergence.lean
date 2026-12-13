/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.SecondHypercohomologySpectralSequence
public import MathlibExt.Algebra.Homology.SpectralObject.AbutmentFiltration

meta import Lean.Elab.Tactic.Omega

/-!
# Finite convergence of the second hypercohomology spectral sequence

For `K ≥ a`, the endpoint interval `(-∞, b)` vanishes when `b ≤ a`.
Left t-exactness of `R⁺F` makes the cohomology of `(b, +∞)` vanish below
`b`. Thus at `(p, q)` both omitted endpoint intervals vanish once
`r ≥ max(2, p + 1, q - a + 2)`.

The stable page is the associated graded of the actual restriction-kernel
filtration on `H^(p+q)(R⁺F K)`. This filtration is zero at `a` and full
at `p + q + 1`. These finite endpoint statements give bounded-below
convergence without a Mittag--Leffler or supplied convergence hypothesis.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC wC uD vD wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The actual filtration on cohomology of the original right-derived complex. -/
def secondHypercohomologyFiltration (K : DerivedCategory.Plus C) (n : ℤ) (i : EInt) :
    Subobject ((DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj K)) :=
  (secondHypercohomologySpectralObject F K).stableIntervalKernelFiltration n i

/-- Increasing the Postnikov cut increases the actual cohomology filtration. -/
theorem secondHypercohomologyFiltration_monotone (K : DerivedCategory.Plus C) (n : ℤ) :
    Monotone (secondHypercohomologyFiltration F K n) :=
  (secondHypercohomologySpectralObject F K).stableIntervalKernelFiltration_monotone n

/-- The associated graded is the cokernel of the inclusion of the two actual
adjacent filtration subobjects in `Hⁿ(R⁺F K)`. -/
def secondHypercohomologyGraded (K : DerivedCategory.Plus C) (n q : ℤ) : D :=
  cokernel (Subobject.ofLE
    (secondHypercohomologyFiltration F K n (q : EInt))
    (secondHypercohomologyFiltration F K n ((q + 1 : ℤ) : EInt))
    (secondHypercohomologyFiltration_monotone F K n (show
      (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)))

/-- The lower omitted interval is zero in every degree when its upper cut
is at or below the original input bound. -/
theorem secondHypercohomologyLeftEndpoint_isZero (K : DerivedCategory.Plus C)
    (a b n : ℤ) [K.IsGE a] (hb : b ≤ a) :
    IsZero (((secondHypercohomologySpectralObject F K).H n).obj
      (mk₁ (homOfLE (show (⊥ : EInt) ≤ (b : EInt) from bot_le)))) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
  haveI : K.IsGE b := t.isGE_of_ge K b a hb
  change IsZero ((H.shift n).obj ((t.truncLT b).obj K))
  exact (H.shift n).map_isZero (t.isZero_truncLT_obj_of_isGE b K)

/-- The right omitted interval is zero below its cut, by the earned lower
bound on the image under the bounded-below right-derived functor. -/
theorem secondHypercohomologyRightEndpoint_isZero (K : DerivedCategory.Plus C)
    (b n : ℤ) (hn : n < b) :
    IsZero (((secondHypercohomologySpectralObject F K).H n).obj
      (mk₁ (homOfLE (show (b : EInt) ≤ (⊤ : EInt) from le_top)))) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  haveI : ((t.truncGE b).obj K).IsGE b := by dsimp [t]; infer_instance
  haveI := F.rightDerivedFunctorPlus_obj_isGE ((t.truncGE b).obj K) b
  change IsZero ((DerivedCategory.Plus.homologyFunctor D n).obj
    (F.rightDerivedFunctorPlus.obj ((t.truncGE b).obj K)))
  exact DerivedCategory.Plus.isZero_homology_of_isGE _ b n hn

/-- At the input bound the actual filtration is zero. -/
theorem secondHypercohomologyFiltration_eq_bot (K : DerivedCategory.Plus C)
    (a n : ℤ) [K.IsGE a] :
    secondHypercohomologyFiltration F K n (a : EInt) = ⊥ :=
  (secondHypercohomologySpectralObject F K).stableIntervalKernelFiltration_eq_bot n
    (a : EInt) (secondHypercohomologyLeftEndpoint_isZero F K a a n le_rfl)

/-- After the total degree the actual filtration is the full cohomology object. -/
theorem secondHypercohomologyFiltration_eq_top (K : DerivedCategory.Plus C) (n : ℤ) :
    secondHypercohomologyFiltration F K n ((n + 1 : ℤ) : EInt) = ⊤ :=
  (secondHypercohomologySpectralObject F K).stableIntervalKernelFiltration_eq_top n
    ((n + 1 : ℤ) : EInt) (secondHypercohomologyRightEndpoint_isZero F K (n + 1) n (by omega))

/-- The abutment itself vanishes below the original lower bound. -/
theorem secondHypercohomologyAbutment_isZero_below (K : DerivedCategory.Plus C)
    (a n : ℤ) [K.IsGE a] (hn : n < a) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj K)) :=
  F.isZero_rightDerivedFunctorPlus_homology_of_lt K a n hn

/-- The explicit sufficient page bound for stabilization at `(p,q)`. -/
def secondHypercohomologyStabilizationIndex (p q a : ℤ) : ℤ :=
  max 2 (max (p + 1) (q - a + 2))

/-- A page at or above the explicit bound is the associated graded of the
actual cohomology filtration. Both endpoint vanishing inputs are proved. -/
def secondHypercohomologyStablePageIso (K : DerivedCategory.Plus C)
    (a : ℤ) [K.IsGE a] (p q r : ℤ)
    (hr : secondHypercohomologyStabilizationIndex p q a ≤ r) :
    ((secondHypercohomologySpectralSequence F K).page r (by
      dsimp [secondHypercohomologyStabilizationIndex] at hr; omega)).X (p, q) ≅
      secondHypercohomologyGraded F K (p + q) q := by
  let Y := secondHypercohomologySpectralObject F K
  have hr₂ : 2 ≤ r := by dsimp [secondHypercohomologyStabilizationIndex] at hr; omega
  have hLeftBound : q - r + 2 ≤ a := by
    dsimp [secondHypercohomologyStabilizationIndex] at hr; omega
  have hRightBound : p + q - 1 < q + r - 1 := by
    dsimp [secondHypercohomologyStabilizationIndex] at hr; omega
  have hLeft := secondHypercohomologyLeftEndpoint_isZero F K a (q - r + 2)
    (p + q + 1) hLeftBound
  have hRight := secondHypercohomologyRightEndpoint_isZero F K (q + r - 1)
    (p + q - 1) hRightBound
  exact Y.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological r hr₂ (p, q)
      ((q - r + 2 : ℤ) : EInt) (q : EInt) ((q + 1 : ℤ) : EInt)
      ((q + r - 1 : ℤ) : EInt) rfl rfl rfl rfl
      (p + q - 1) (p + q) (p + q + 1) rfl (by omega) rfl ≪≫
    Y.finiteIntervalKernelGradedIso (p + q)
      (show ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) by simp; omega)
      (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
      (show ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) by simp; omega)
      hLeft hRight

/-- The actual input map induces the map of adjacent cohomology filtration grades. -/
def secondHypercohomologyGradedMap {K L : DerivedCategory.Plus C} (f : K ⟶ L) (n q : ℤ) :
    secondHypercohomologyGraded F K n q ⟶ secondHypercohomologyGraded F L n q :=
  ((secondHypercohomologySpectralObjectFunctor F).map f).stableIntervalKernelGradedMap n
    (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)

/-- All outgoing differentials at the stable position vanish by the retained lower support. -/
theorem secondHypercohomologyStable_outgoing_zero (K : DerivedCategory.Plus C)
    (a : ℤ) [K.IsGE a] (p q r : ℤ)
    (hr : secondHypercohomologyStabilizationIndex p q a ≤ r) :
    ((secondHypercohomologySpectralSequence F K).page r (by
      dsimp [secondHypercohomologyStabilizationIndex] at hr; omega)).d
      (p, q) (p + r, q + 1 - r) = 0 := by
  have hr₂ : 2 ≤ r := by dsimp [secondHypercohomologyStabilizationIndex] at hr; omega
  have hq : q + 1 - r < a := by
    dsimp [secondHypercohomologyStabilizationIndex] at hr; omega
  exact (secondHypercohomologyPage_isZero_below_bound F K a r hr₂
    (p + r) (q + 1 - r) hq).eq_of_tgt _ _

/-- All incoming differentials at the stable position vanish by negative-index support. -/
theorem secondHypercohomologyStable_incoming_zero (K : DerivedCategory.Plus C)
    (a : ℤ) [K.IsGE a] (p q r : ℤ)
    (hr : secondHypercohomologyStabilizationIndex p q a ≤ r) :
    ((secondHypercohomologySpectralSequence F K).page r (by
      dsimp [secondHypercohomologyStabilizationIndex] at hr; omega)).d
      (p - r, q + r - 1) (p, q) = 0 := by
  have hr₂ : 2 ≤ r := by dsimp [secondHypercohomologyStabilizationIndex] at hr; omega
  have hp : p - r < 0 := by dsimp [secondHypercohomologyStabilizationIndex] at hr; omega
  exact (secondHypercohomologyPage_isZero_of_negative F K r hr₂
    (p - r) (q + r - 1) hp).eq_of_src _ _

/-- Stabilization is natural for the same Postnikov spectral-object map and
the original map of actual cohomology filtration grades. -/
theorem secondHypercohomologyStablePageIso_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (a : ℤ) [K.IsGE a] [L.IsGE a]
    (p q r : ℤ) (hr : secondHypercohomologyStabilizationIndex p q a ≤ r) :
    (secondHypercohomologyPageMap F f r (by
        dsimp [secondHypercohomologyStabilizationIndex] at hr; omega)).f (p, q) ≫
        (secondHypercohomologyStablePageIso F L a p q r hr).hom =
      (secondHypercohomologyStablePageIso F K a p q r hr).hom ≫
        secondHypercohomologyGradedMap F f (p + q) q := by
  let Y := secondHypercohomologySpectralObject F K
  let Z := secondHypercohomologySpectralObject F L
  let φ := (secondHypercohomologySpectralObjectFunctor F).map f
  have hr₂ : 2 ≤ r := by dsimp [secondHypercohomologyStabilizationIndex] at hr; omega
  have hLeftBound : q - r + 2 ≤ a := by
    dsimp [secondHypercohomologyStabilizationIndex] at hr; omega
  have hRightBound : p + q - 1 < q + r - 1 := by
    dsimp [secondHypercohomologyStabilizationIndex] at hr; omega
  let h₀₁ : ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) := by simp; omega
  let h₁₂ : (q : EInt) ≤ ((q + 1 : ℤ) : EInt) := by simp
  let h₂₃ : ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) := by simp; omega
  let hLeftY := secondHypercohomologyLeftEndpoint_isZero F K a (q - r + 2)
    (p + q + 1) hLeftBound
  let hRightY := secondHypercohomologyRightEndpoint_isZero F K (q + r - 1)
    (p + q - 1) hRightBound
  let hLeftZ := secondHypercohomologyLeftEndpoint_isZero F L a (q - r + 2)
    (p + q + 1) hLeftBound
  let hRightZ := secondHypercohomologyRightEndpoint_isZero F L (q + r - 1)
    (p + q - 1) hRightBound
  let gY := Y.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological r hr₂
    (p, q) ((q - r + 2 : ℤ) : EInt) (q : EInt) ((q + 1 : ℤ) : EInt)
    ((q + r - 1 : ℤ) : EInt) rfl rfl rfl rfl
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) rfl
  let gZ := Z.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological r hr₂
    (p, q) ((q - r + 2 : ℤ) : EInt) (q : EInt) ((q + 1 : ℤ) : EInt)
    ((q + r - 1 : ℤ) : EInt) rfl rfl rfl rfl
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) rfl
  let eY := Y.finiteIntervalKernelGradedIso (p + q) h₀₁ h₁₂ h₂₃ hLeftY hRightY
  let eZ := Z.finiteIntervalKernelGradedIso (p + q) h₀₁ h₁₂ h₂₃ hLeftZ hRightZ
  have hPage := φ.spectralSequencePageMap_f Abelian.SpectralObject.coreE₂Cohomological
    r hr₂ (p, q)
  change (secondHypercohomologyPageMap F f r hr₂).f (p, q) ≫ gZ.hom =
    gY.hom ≫ φ.EMap (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
      (p + q - 1) (p + q) (p + q + 1) (by omega) rfl at hPage
  have hGrade := φ.finiteIntervalKernelGradedIso_naturality (p + q)
    h₀₁ h₁₂ h₂₃ hLeftY hRightY hLeftZ hRightZ
  change φ.EMap (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
      (p + q - 1) (p + q) (p + q + 1) (by omega) rfl ≫ eZ.hom =
    eY.hom ≫ secondHypercohomologyGradedMap F f (p + q) q at hGrade
  change (secondHypercohomologyPageMap F f r hr₂).f (p, q) ≫ (gZ.hom ≫ eZ.hom) =
    (gY.hom ≫ eY.hom) ≫ secondHypercohomologyGradedMap F f (p + q) q
  rw [← Category.assoc, hPage, Category.assoc, hGrade, ← Category.assoc]

end CategoryTheory.Functor
