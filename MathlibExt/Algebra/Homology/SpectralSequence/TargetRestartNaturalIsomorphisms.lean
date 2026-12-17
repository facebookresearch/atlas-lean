/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetRestartCoefficientNaturality

/-!
# **Natural isomorphisms for exact target transport and finite restart**

The two original restart-target paths form natural isomorphisms with the
same source and target functors. Their equality is the canonical
infinity-restart comparison square at every spectral sequence.
Coefficient transformations preserve these natural isomorphisms.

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

/-- **Source restart followed by exact target comparison is its original natural Iso**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). The natural isomorphisms \(\mathfrak
A_{F,N}\) and \(\mathfrak B_{F,N}\) are the two restart-target composites displayed below, as
functions of \(E\). Composition \(a;b\) means first \(a\), then \(b\).

\[
\mathfrak A_{F,N}(E)=F(\rho_{E,N});\alpha_{F,R_NE}.
\]

Source: derived here.
-/
def nativeSourceRestartTargetNatIso (pq : κ) (N : ℕ) :
    nativeInfinityPageFunctor (C := C) (c := c) (r₀ := r₀) pq ⋙ F ≅
      restrictStartFunctor (C := C) (c := c) (r₀ := r₀)
        (r₁ := r₀ + (N : ℤ)) (by omega) ⋙
        (F.mapSpectralSequenceFunctor (c := c) (r₀ := r₀ + (N : ℤ)) ⋙
          nativeInfinityPageFunctor (C := D) (c := c) (r₀ := r₀ + (N : ℤ)) pq) :=
  NatIso.ofComponents
    (fun E => F.mapIso (nativeInfinityRestrictStartIso E pq N) ≪≫
      nativeTargetInfinityIso F (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq)
    (fun {E E'} φ => by
      change F.map (nativeInfinityMap φ pq) ≫
          (F.map (nativeInfinityRestrictStartIso E' pq N).hom ≫
            (nativeTargetInfinityIso F
              (E'.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom) =
        (F.map (nativeInfinityRestrictStartIso E pq N).hom ≫
          (nativeTargetInfinityIso F
            (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom) ≫
          nativeInfinityMap (F.mapSpectralSequenceMap
            (restrictStartMap (r₁ := r₀ + (N : ℤ)) φ (by omega))) pq
      calc
        _ = F.map (nativeInfinityRestrictStartIso E pq N).hom ≫
            F.map (nativeInfinityMap (restrictStartMap (r₁ := r₀ + (N : ℤ)) φ
              (by omega)) pq) ≫
              (nativeTargetInfinityIso F
                (E'.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom := by
          simpa only [F.map_comp, Category.assoc] using congrArg
            (fun f => F.map f ≫ (nativeTargetInfinityIso F
              (E'.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom)
            (nativeInfinityRestrictStartIso_naturality φ pq N)
        _ = _ := by
          rw [nativeTargetInfinityIso_naturality]
          simp only [Category.assoc])

/-- **Target comparison followed by the actual mapped restart gives the same natural Iso**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). The natural isomorphisms \(\mathfrak
A_{F,N}\) and \(\mathfrak B_{F,N}\) are the two restart-target composites displayed below, as
functions of \(E\). Composition \(a;b\) means first \(a\), then \(b\).

\[
\mathfrak B_{F,N}(E)=\alpha_{F,E};\rho_{F_*E,N}.
\]

Source: derived here.
-/
def nativeTargetSourceRestartNatIso (pq : κ) (N : ℕ) :
    nativeInfinityPageFunctor (C := C) (c := c) (r₀ := r₀) pq ⋙ F ≅
      restrictStartFunctor (C := C) (c := c) (r₀ := r₀)
        (r₁ := r₀ + (N : ℤ)) (by omega) ⋙
        (F.mapSpectralSequenceFunctor (c := c) (r₀ := r₀ + (N : ℤ)) ⋙
          nativeInfinityPageFunctor (C := D) (c := c) (r₀ := r₀ + (N : ℤ)) pq) :=
  NatIso.ofComponents
    (fun E => nativeTargetInfinityIso F E pq ≪≫
      nativeInfinityRestrictStartIso (F.mapSpectralSequence E) pq N)
    (fun {E E'} φ => by
      change F.map (nativeInfinityMap φ pq) ≫
          ((nativeTargetInfinityIso F E' pq).hom ≫
            (nativeInfinityRestrictStartIso (F.mapSpectralSequence E') pq N).hom) =
        ((nativeTargetInfinityIso F E pq).hom ≫
          (nativeInfinityRestrictStartIso (F.mapSpectralSequence E) pq N).hom) ≫
          nativeInfinityMap (restrictStartMap (r₁ := r₀ + (N : ℤ))
            (F.mapSpectralSequenceMap φ) (by omega)) pq
      rw [nativeTargetInfinityIso_naturality_assoc,
        nativeInfinityRestrictStartIso_naturality]
      simp only [Category.assoc])

/-- **Two complete functor-level source-target restart paths agree**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). The natural isomorphisms \(\mathfrak
A_{F,N}\) and \(\mathfrak B_{F,N}\) are the two restart-target composites displayed below, as
functions of \(E\). Composition \(a;b\) means first \(a\), then \(b\).

\[
\mathfrak A_{F,N}=\mathfrak B_{F,N}.
\]

Source: derived here.
-/
theorem nativeSourceRestartTargetNatIso_eq (pq : κ) (N : ℕ) :
    nativeSourceRestartTargetNatIso F pq N = nativeTargetSourceRestartNatIso F pq N := by
  apply Iso.ext
  apply NatTrans.ext'
  funext E
  exact nativeTargetInfinityRestrictStartIso F E pq N

variable (G : C ⥤ D) [G.PreservesZeroMorphisms] [G.PreservesHomology]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesLimitsOfSize.{0, 0} G] [PreservesColimitsOfSize.{0, 0} G]

/-- **Coefficient transformations retain the complete functor-level restart-target square**

Let \(C,D\) be abelian categories with the intersections and unions defining the infinity
stages. Let \(F:C\to D\) preserve zero morphisms, homology, finite limits and colimits, and
all limits and colimits of diagrams whose object and morphism types lie in
\(\mathrm{Type}_0\). Let \(E\) start at \(r_0\), take a degree \(p\), and take \(N\in\mathbf
N\). Write \(R_NE=E|_{r_0+N}\), \(\rho_{E,N}:E_\infty^p\cong(R_NE)_\infty^p\), and
\(\alpha_{F,E}:F(E_\infty^p)\cong(F_*E)_\infty^p\). Let \(G:C\to D\) preserve zero morphisms
and homology, with \(\tau:F\to G\). Write \(\tau_\infty(E,p)\) for its induced infinity map.
Here \(G\) has the same finite and \(\mathrm{Type}_0\)-diagram limit and colimit preservation
properties as \(F\). The natural isomorphisms \(\mathfrak A_{F,N}\) and \(\mathfrak B_{F,N}\)
are the two restart-target composites displayed below, as functions of \(E\). Composition
\(a;b\) means first \(a\), then \(b\).

\[
\tau_{E_\infty};\mathfrak A_{G,N}(E)=\mathfrak A_{F,N}(E);\tau_\infty(R_NE).
\]

Source: derived here.
-/
theorem nativeSourceRestartTargetNatIso_coefficient
    (τ : F ⟶ G) (pq : κ) (N : ℕ) :
    Functor.whiskerLeft (nativeInfinityPageFunctor (C := C) (c := c) (r₀ := r₀) pq) τ ≫
        (nativeSourceRestartTargetNatIso G pq N).hom =
      (nativeSourceRestartTargetNatIso F pq N).hom ≫
        Functor.whiskerLeft
          (restrictStartFunctor (C := C) (c := c) (r₀ := r₀)
            (r₁ := r₀ + (N : ℤ)) (by omega))
          (Functor.whiskerRight
            (Functor.mapSpectralSequenceFunctorNatTrans (c := c)
              (r₀ := r₀ + (N : ℤ)) τ)
            (nativeInfinityPageFunctor (C := D) (c := c) (r₀ := r₀ + (N : ℤ)) pq)) := by
  apply NatTrans.ext'
  funext E
  change τ.app (nativeInfinityPage E pq) ≫
      G.map (nativeInfinityRestrictStartIso E pq N).hom ≫
        (nativeTargetInfinityIso G
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom =
    F.map (nativeInfinityRestrictStartIso E pq N).hom ≫
      (nativeTargetInfinityIso F
        (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))) pq
  calc
    _ = F.map (nativeInfinityRestrictStartIso E pq N).hom ≫
        τ.app (nativeInfinityPage
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq) ≫
          (nativeTargetInfinityIso G
            (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (nativeTargetInfinityIso G
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq).hom)
        (τ.naturality (nativeInfinityRestrictStartIso E pq N).hom).symm
    _ = _ := by rw [nativeTargetInfinityIso_coefficient]

end CategoryTheory.SpectralSequence
