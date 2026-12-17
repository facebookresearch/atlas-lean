/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetInfinityRestart
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetCoefficientInterchange

/-!
# **Coefficient transformations across a finite restart**

The exact-target comparison, a later starting page, and an arbitrary
coefficient transformation form a commuting infinity diagram. The square also
retains a spectral-sequence morphism and vertical coefficient composition.
Only the functor whose canonical infinity comparison occurs needs to preserve
the countable diagrams; the other coefficient functors supply their mapped
spectral sequences and the original restart isomorphisms.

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
  {F G H : C ⥤ D}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesLimitsOfSize.{0, 0} F] [PreservesColimitsOfSize.{0, 0} F]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- **Coefficient transformation and the exact-target restart comparison preserve both routes**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). Let \(G:C\to D\) preserve zero morphisms
and homology, with \(\tau:F\to G\). Write \(\tau_\infty(E,p)\) for its induced infinity map.
Composition \(a;b\) means first \(a\), then \(b\).

\[
F(\rho_{E,N});\alpha_{F,R_NE};\tau_\infty(R_NE)=\alpha_{F,E};\tau_\infty(E);\rho_{G_*E,N}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetInfinityRestrictStartIso_coefficient
    (τ : F ⟶ G) (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    F.map (nativeInfinityRestrictStartIso E pq N).hom ≫
        (nativeTargetInfinityIso F
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom ≫
          nativeInfinityMap
            (Functor.mapSpectralSequenceNatTrans τ
              (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))) pq =
      (nativeTargetInfinityIso F E pq).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) pq ≫
          (nativeInfinityRestrictStartIso (G.mapSpectralSequence E) pq N).hom := by
  let R := E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  calc
    _ = (nativeTargetInfinityIso F E pq).hom ≫
        (nativeInfinityRestrictStartIso (F.mapSpectralSequence E) pq N).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ R) pq := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ R) pq)
        (nativeTargetInfinityRestrictStartIso F E pq N)
    _ = _ := by
      have h := nativeInfinityRestrictStartIso_naturality
        (Functor.mapSpectralSequenceNatTrans τ E) pq N
      rw [← Functor.mapSpectralSequenceNatTrans_restrictStart] at h
      simpa only [Category.assoc] using congrArg
        (fun f => (nativeTargetInfinityIso F E pq).hom ≫ f) h.symm

/-- **Successive coefficient components retain the same restart diagram**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). Let \(G,H:C\to D\) preserve zero morphisms
and homology, with \(\tau:F\to G\) and \(\sigma:G\to H\). Write \(\tau_\infty(E,p)\) for its
induced infinity map. Composition \(a;b\) means first \(a\), then \(b\).

\[
F(\rho_{E,N}); \alpha_{F,R_NE}; \tau_\infty(R_NE); \sigma_\infty(R_NE) = \alpha_{F,E};
\tau_\infty(E); \sigma_\infty(E); \rho_{H_*E,N}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetInfinityRestrictStartIso_coefficient_comp
    (τ : F ⟶ G) (σ : G ⟶ H) (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    F.map (nativeInfinityRestrictStartIso E pq N).hom ≫
        (nativeTargetInfinityIso F
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ
            (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))) pq ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans σ
            (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))) pq =
      (nativeTargetInfinityIso F E pq).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) pq ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans σ E) pq ≫
            (nativeInfinityRestrictStartIso (H.mapSpectralSequence E) pq N).hom := by
  have h := nativeTargetInfinityRestrictStartIso_coefficient (τ ≫ σ) E pq N
  rw [Functor.mapSpectralSequenceNatTrans_comp, nativeInfinityMap_comp,
    Functor.mapSpectralSequenceNatTrans_comp, nativeInfinityMap_comp] at h
  simpa only [Category.assoc] using h

/-- **Source morphism, a finite restart and a coefficient transformation preserve the cube**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). Let \(G:C\to D\) preserve zero morphisms
and homology, with \(\tau:F\to G\). Write \(\tau_\infty(E,p)\) for its induced infinity map.
Let \(\varphi:E\to E^{\prime}\) be a spectral-sequence morphism, and write \(\varphi_\infty\) for
its induced infinity map. Composition \(a;b\) means first \(a\), then \(b\).

\[
F(\varphi_\infty); F(\rho_{E^{\prime},N}); \alpha_{F,R_NE^{\prime}};
\tau_\infty(R_NE^{\prime}) = \alpha_{F,E}; \tau_\infty(E); \rho_{G_*E,N};
(R_NG_*\varphi)_\infty.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetInfinityRestrictStartIso_coefficient_source
    (τ : F ⟶ G) {E E' : SpectralSequence C c r₀} (φ : E ⟶ E') (pq : κ) (N : ℕ) :
    F.map (nativeInfinityMap φ pq) ≫ F.map (nativeInfinityRestrictStartIso E' pq N).hom ≫
        (nativeTargetInfinityIso F
          (E'.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ
            (E'.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))) pq =
      (nativeTargetInfinityIso F E pq).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) pq ≫
          (nativeInfinityRestrictStartIso (G.mapSpectralSequence E) pq N).hom ≫
            nativeInfinityMap (restrictStartMap (r₁ := r₀ + (N : ℤ))
              (G.mapSpectralSequenceMap φ) (by omega)) pq := by
  calc
    _ = F.map (nativeInfinityMap φ pq) ≫ (nativeTargetInfinityIso F E' pq).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E') pq ≫
          (nativeInfinityRestrictStartIso (G.mapSpectralSequence E') pq N).hom := by
      rw [nativeTargetInfinityRestrictStartIso_coefficient]
    _ = (nativeTargetInfinityIso F E pq).hom ≫
        nativeInfinityMap (F.mapSpectralSequenceMap φ) pq ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E') pq ≫
            (nativeInfinityRestrictStartIso (G.mapSpectralSequence E') pq N).hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E') pq ≫
          (nativeInfinityRestrictStartIso (G.mapSpectralSequence E') pq N).hom)
        (nativeTargetInfinityIso_naturality F φ pq)
    _ = (nativeTargetInfinityIso F E pq).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) pq ≫
          nativeInfinityMap (G.mapSpectralSequenceMap φ) pq ≫
            (nativeInfinityRestrictStartIso (G.mapSpectralSequence E') pq N).hom := by
      rw [nativeInfinityCoefficient_interchange_assoc]
    _ = _ := by rw [nativeInfinityRestrictStartIso_naturality]

end CategoryTheory.SpectralSequence
