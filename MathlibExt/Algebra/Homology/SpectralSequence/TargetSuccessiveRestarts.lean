/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetRestartCoefficientNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartComposition

/-!
# **Exact-target transport under successive finite restarts**

The canonical target comparison preserves two and three successive changes
of starting page, including a coefficient transformation at the final page.
The comparisons use the original restart maps at each actual starting page.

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
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesLimitsOfSize.{0, 0} F] [PreservesColimitsOfSize.{0, 0} F]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- **Exact target transport retains the two original successive restart maps**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). Take \(M,L\in\mathbf N\) as needed;
\(R_MR_NE\) starts at \(r_0+N+M\), and \(R_LR_MR_NE\) at \(r_0+N+M+L\). Composition \(a;b\)
means first \(a\), then \(b\).

\[
F(\rho_{E,N});F(\rho_{R_NE,M});\alpha_{F,R_MR_NE}=\alpha_{F,E};\rho_{F_*E,N};\rho_{R_NF_*E,M}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetInfinityRestrictStartIso_two
    (E : SpectralSequence C c r₀) (pq : κ) (N M : ℕ) :
    F.map (nativeInfinityRestrictStartIso E pq N).hom ≫
        F.map (nativeInfinityRestrictStartIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M).hom ≫
          (nativeTargetInfinityIso F
            ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
              (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)) pq).hom =
      (nativeTargetInfinityIso F E pq).hom ≫
        (nativeInfinityRestrictStartIso (F.mapSpectralSequence E) pq N).hom ≫
          (nativeInfinityRestrictStartIso
            ((F.mapSpectralSequence E).restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))
            pq M).hom := by
  let R := E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  calc
    _ = F.map (nativeInfinityRestrictStartIso E pq N).hom ≫
        (nativeTargetInfinityIso F R pq).hom ≫
          (nativeInfinityRestrictStartIso (F.mapSpectralSequence R) pq M).hom := by
      rw [nativeTargetInfinityRestrictStartIso]
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (nativeInfinityRestrictStartIso (F.mapSpectralSequence R) pq M).hom)
        (nativeTargetInfinityRestrictStartIso F E pq N)

/-- **Final coefficient transformation preserves both successive source restarts**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). Let \(G:C\to D\) preserve zero morphisms
and homology, with \(\tau:F\to G\). Write \(\tau_\infty(E,p)\) for its induced infinity map.
Take \(M,L\in\mathbf N\) as needed; \(R_MR_NE\) starts at \(r_0+N+M\), and \(R_LR_MR_NE\) at
\(r_0+N+M+L\). Composition \(a;b\) means first \(a\), then \(b\).

\[
F(\rho_{E,N}); F(\rho_{R_NE,M}); \alpha_{F,R_MR_NE}; \tau_\infty(R_MR_NE) = \alpha_{F,E};
\tau_\infty(E); \rho_{G_*E,N}; \rho_{R_NG_*E,M}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetInfinityRestrictStartIso_two_coefficient
    (τ : F ⟶ G) (E : SpectralSequence C c r₀) (pq : κ) (N M : ℕ) :
    F.map (nativeInfinityRestrictStartIso E pq N).hom ≫
        F.map (nativeInfinityRestrictStartIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M).hom ≫
          (nativeTargetInfinityIso F
            ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
              (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)) pq).hom ≫
            nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ
              ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
                (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega))) pq =
      (nativeTargetInfinityIso F E pq).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) pq ≫
          (nativeInfinityRestrictStartIso (G.mapSpectralSequence E) pq N).hom ≫
            (nativeInfinityRestrictStartIso
              ((G.mapSpectralSequence E).restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))
              pq M).hom := by
  let R := E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  calc
    _ = F.map (nativeInfinityRestrictStartIso E pq N).hom ≫
        (nativeTargetInfinityIso F R pq).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ R) pq ≫
            (nativeInfinityRestrictStartIso (G.mapSpectralSequence R) pq M).hom := by
      rw [nativeTargetInfinityRestrictStartIso_coefficient]
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (nativeInfinityRestrictStartIso (G.mapSpectralSequence R) pq M).hom)
        (nativeTargetInfinityRestrictStartIso_coefficient τ E pq N)

/-- **Exact target transport retains the three original successive restart maps**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). Take \(M,L\in\mathbf N\) as needed;
\(R_MR_NE\) starts at \(r_0+N+M\), and \(R_LR_MR_NE\) at \(r_0+N+M+L\). Composition \(a;b\)
means first \(a\), then \(b\).

\[
F(\rho_{E,N}); F(\rho_{R_NE,M}); F(\rho_{R_MR_NE,L}); \alpha_{F,R_LR_MR_NE} = \alpha_{F,E};
\rho_{F_*E,N}; \rho_{R_NF_*E,M}; \rho_{R_MR_NF_*E,L}.
\]

Source: derived here.
-/
@[reassoc]
theorem nativeTargetInfinityRestrictStartIso_three
    (E : SpectralSequence C c r₀) (pq : κ) (N M L : ℕ) :
    F.map (nativeInfinityRestrictStartIso E pq N).hom ≫
        F.map (nativeInfinityRestrictStartIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq M).hom ≫
          F.map (nativeInfinityRestrictStartIso
            ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
              (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)) pq L).hom ≫
            (nativeTargetInfinityIso F
              (((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
                (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)).restrictStart
                (r₁ := ((r₀ + (N : ℤ)) + (M : ℤ)) + (L : ℤ)) (by omega)) pq).hom =
      (nativeTargetInfinityIso F E pq).hom ≫
        (nativeInfinityRestrictStartIso (F.mapSpectralSequence E) pq N).hom ≫
          (nativeInfinityRestrictStartIso
            ((F.mapSpectralSequence E).restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))
            pq M).hom ≫
            (nativeInfinityRestrictStartIso
              (((F.mapSpectralSequence E).restrictStart (r₁ := r₀ + (N : ℤ))
                (by omega)).restrictStart (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega))
              pq L).hom := by
  let R := (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).restrictStart
    (r₁ := (r₀ + (N : ℤ)) + (M : ℤ)) (by omega)
  rw [nativeTargetInfinityRestrictStartIso]
  simpa only [Category.assoc] using congrArg
    (fun f => f ≫ (nativeInfinityRestrictStartIso (F.mapSpectralSequence R) pq L).hom)
    (nativeTargetInfinityRestrictStartIso_two (F := F) E pq N M)

end CategoryTheory.SpectralSequence
