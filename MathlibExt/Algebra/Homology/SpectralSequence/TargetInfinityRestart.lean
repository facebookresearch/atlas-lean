/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetInfinityFiniteProjection
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetRestrictStart

/-!
# **Exact target transport and infinity restart**

For an exact functor \(F\) preserving the countable cycle and boundary diagrams,
the two paths from \(F(E_\infty)\) to \((F(E|_{r_0+N}))_\infty\) agree.
The cycle equation follows from the original projection to page \(r_0+N\);
the quotient equation follows from its epic cycle-class projection.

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

local instance {X Y : C} (f : X ⟶ Y) [Epi f] : Epi (F.map f) :=
  preserves_epi_of_preservesColimit F f

/-- **Infinity-cycle restart map commutes with the canonical exact-target comparison**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). The superscript \(Z\) denotes the
corresponding map or comparison on infinity cycles. Composition \(a;b\) means first \(a\),
then \(b\).

\[
F(\rho^Z_{E,N});\alpha^{Z_\infty}_{F,R_NE}=\alpha^{Z_\infty}_{F,E};\rho^Z_{F_*E,N}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetRestartInfinityCyclesMap
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    F.map (nativeRestartInfinityCyclesMap E pq N) ≫
        (nativeTargetInfinityCyclesIso F
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom =
      (nativeTargetInfinityCyclesIso F E pq).hom ≫
        nativeRestartInfinityCyclesMap (F.mapSpectralSequence E) pq N := by
  let R := E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  let S := (F.mapSpectralSequence E).restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  apply (cancel_mono ((nativeInfinityCycles S pq).arrow ≫
    (nativeRestartPageXIso (F.mapSpectralSequence E) pq N 0).hom)).1
  calc
    _ = F.map (nativeRestartInfinityCyclesMap E pq N) ≫
        F.map (nativeInfinityCycles R pq).arrow ≫
          (nativeRestartPageXIso (F.mapSpectralSequence E) pq N 0).hom := by
      simp only [Category.assoc, nativeTargetInfinityCyclesIso_arrow_assoc]
    _ = F.map (nativeRestartInfinityCyclesMap E pq N ≫
        (nativeInfinityCycles R pq).arrow ≫ (nativeRestartPageXIso E pq N 0).hom) := by
      rw [← nativeTargetRestartInitialPageXIso_hom F E pq N,
        ← F.map_comp, ← F.map_comp]
    _ = F.map (nativeInfinityCyclesFiniteProjection E pq N) := by
      rw [nativeRestartInfinityCyclesMap_finiteProjection]
      rfl
    _ = (nativeTargetInfinityCyclesIso F E pq).hom ≫
        nativeInfinityCyclesFiniteProjection (F.mapSpectralSequence E) pq N :=
      nativeTargetInfinityCyclesFiniteProjection F E pq N
    _ = _ := by
      change (nativeTargetInfinityCyclesIso F E pq).hom ≫
          (nativeInfinityCyclesToStage (F.mapSpectralSequence E) pq N ≫
            nativeFinitePageProjection (F.mapSpectralSequence E) pq N) = _
      rw [← nativeRestartInfinityCyclesMap_finiteProjection]
      simp only [Category.assoc]

/-- **Canonical infinity quotient comparison commutes with a finite restart**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). Composition \(a;b\) means first \(a\),
then \(b\).

\[
F(\rho_{E,N});\alpha_{F,R_NE}=\alpha_{F,E};\rho_{F_*E,N}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetInfinityRestrictStartIso
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    F.map (nativeInfinityRestrictStartIso E pq N).hom ≫
        (nativeTargetInfinityIso F
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom =
      (nativeTargetInfinityIso F E pq).hom ≫
        (nativeInfinityRestrictStartIso (F.mapSpectralSequence E) pq N).hom := by
  let R := E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  let S := (F.mapSpectralSequence E).restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  apply (cancel_epi (F.map (nativeInfinityPageProjection E pq))).1
  calc
    _ = F.map (nativeRestartInfinityCyclesMap E pq N) ≫
        F.map (nativeInfinityPageProjection R pq) ≫
          (nativeTargetInfinityIso F R pq).hom := by
      simpa only [F.map_comp, Category.assoc] using congrArg
        (fun f => F.map f ≫ (nativeTargetInfinityIso F R pq).hom)
        (nativeInfinityRestrictStartIso_projection E pq N)
    _ = F.map (nativeRestartInfinityCyclesMap E pq N) ≫
        (nativeTargetInfinityCyclesIso F R pq).hom ≫
          nativeInfinityPageProjection S pq := by
      rw [nativeTargetInfinityIso_projection]
    _ = (nativeTargetInfinityCyclesIso F E pq).hom ≫
        nativeRestartInfinityCyclesMap (F.mapSpectralSequence E) pq N ≫
          nativeInfinityPageProjection S pq := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ nativeInfinityPageProjection S pq)
        (nativeTargetRestartInfinityCyclesMap F E pq N)
    _ = (nativeTargetInfinityCyclesIso F E pq).hom ≫
        nativeInfinityPageProjection (F.mapSpectralSequence E) pq ≫
          (nativeInfinityRestrictStartIso (F.mapSpectralSequence E) pq N).hom := by
      rw [← nativeInfinityRestrictStartIso_projection]
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (nativeInfinityRestrictStartIso (F.mapSpectralSequence E) pq N).hom)
        (nativeTargetInfinityIso_projection F E pq).symm

end CategoryTheory.SpectralSequence
