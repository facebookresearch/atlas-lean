/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetKernelCoefficientNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetInfinityCoefficients
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeStableBoundaryEdge

/-!
# **Exact transport of the infinity-to-finite-stage maps**

The inclusion \(Z_\infty E\to Z_N E\), the finite-boundary inclusion
\(B_N E\to B_\infty E\), and the original projection
\(Z_\infty E\to E_{r_0+N}\) commute with exact target transport. The equations
use the canonical comparisons of the displayed subobjects and their original
initial-page arrows.

Source: derived here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD w

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [LocallySmall.{vC} C] [WellPowered.{vC} C] [HasWidePullbacks.{vC} C]
  [HasCoproducts.{vC} C] [HasColimitsOfShape (Discrete ℕ) C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D] [HasColimitsOfShape (Discrete ℕ) D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesLimitsOfSize.{0, 0} F] [PreservesColimitsOfSize.{0, 0} F]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- **Canonical infinity-cycle comparison retains every finite-stage inclusion**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). The symbols \(z_{\infty,N}\),
\(b_{N,\infty}\) and \(\pi_N\) denote the infinity-cycle inclusion, finite-boundary inclusion
and infinity-cycle projection to page \(r_0+N\); superscripts on \(\alpha\) specify cycle or
boundary comparisons. Composition \(a;b\) means first \(a\), then \(b\).

\[
F(z^E_{\infty,N});\alpha^{Z_N}_{F,E}=\alpha^{Z_\infty}_{F,E};z^{F_*E}_{\infty,N}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetInfinityCyclesToStage
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    F.map (nativeInfinityCyclesToStage E pq N) ≫ (nativeTargetCyclesIso F E pq N).hom =
      (nativeTargetInfinityCyclesIso F E pq).hom ≫
        nativeInfinityCyclesToStage (F.mapSpectralSequence E) pq N := by
  apply (cancel_mono (nativeCycles (F.mapSpectralSequence E) pq N).arrow).1
  simp only [nativeInfinityCyclesToStage, Category.assoc,
    nativeTargetCyclesIso_hom_arrow, nativeTargetCyclesIso_hom_arrow_assoc,
    Subobject.ofLE_arrow, Subobject.ofLE_arrow_assoc,
    nativeTargetInfinityCyclesIso_arrow, ← F.map_comp, Subobject.ofLE_arrow]

/-- **Canonical boundary comparisons retain the inclusion of every finite boundary**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). The symbols \(z_{\infty,N}\),
\(b_{N,\infty}\) and \(\pi_N\) denote the infinity-cycle inclusion, finite-boundary inclusion
and infinity-cycle projection to page \(r_0+N\); superscripts on \(\alpha\) specify cycle or
boundary comparisons. Composition \(a;b\) means first \(a\), then \(b\).

\[
F(b^E_{N,\infty});\alpha^{B_\infty}_{F,E}=\alpha^{B_N}_{F,E};b^{F_*E}_{N,\infty}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetBoundaryStageToInfinity
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    F.map (nativeBoundaryStageToInfinity E pq N) ≫
        (nativeTargetInfinityBoundariesIso F E pq).hom =
      (nativeTargetBoundariesIso F E pq N).hom ≫
        nativeBoundaryStageToInfinity (F.mapSpectralSequence E) pq N := by
  apply (cancel_mono (nativeInfinityBoundaries (F.mapSpectralSequence E) pq).arrow).1
  simp only [nativeBoundaryStageToInfinity, Category.assoc,
    nativeTargetInfinityBoundariesIso_arrow, nativeTargetInfinityBoundariesIso_arrow_assoc,
    Subobject.ofLE_arrow, Subobject.ofLE_arrow_assoc,
    nativeTargetBoundariesIso_hom_arrow, ← F.map_comp, Subobject.ofLE_arrow]

/-- **Exact transport preserves the original projection from infinity cycles to a finite page**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). The symbols \(z_{\infty,N}\),
\(b_{N,\infty}\) and \(\pi_N\) denote the infinity-cycle inclusion, finite-boundary inclusion
and infinity-cycle projection to page \(r_0+N\); superscripts on \(\alpha\) specify cycle or
boundary comparisons. Composition \(a;b\) means first \(a\), then \(b\).

\[
F(\pi^E_N)=\alpha^{Z_\infty}_{F,E};\pi^{F_*E}_N.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetInfinityCyclesFiniteProjection
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    F.map (nativeInfinityCyclesFiniteProjection E pq N) =
      (nativeTargetInfinityCyclesIso F E pq).hom ≫
        nativeInfinityCyclesFiniteProjection (F.mapSpectralSequence E) pq N := by
  simp only [nativeInfinityCyclesFiniteProjection, F.map_comp]
  rw [nativeTargetFinitePageProjection F E pq N]
  simpa only [Category.assoc] using congrArg
    (fun f => f ≫ nativeFinitePageProjection (F.mapSpectralSequence E) pq N)
    (nativeTargetInfinityCyclesToStage F E pq N)

end CategoryTheory.SpectralSequence
