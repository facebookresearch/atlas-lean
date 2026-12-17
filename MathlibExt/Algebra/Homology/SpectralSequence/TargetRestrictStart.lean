/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetFunctorCoefficients
public import MathlibExt.Algebra.Homology.SpectralSequence.RestrictStart
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartNaturality

/-!
# **Target functors and a finite change of starting page**

Mapping coefficients commutes with restriction to any later starting page.
The original page maps and the arithmetic page comparison retain this
compatibility, including arbitrary transformations of coefficient functors.

Source: derived here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD w

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ r₁ : ℤ}

/-- **Target transport and restriction have exactly the same pages and successor maps**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms and homology.
Let \(E\) start at \(r_0\), let \(p\) be a degree, and write \(R_{r_1}\) for restriction to a
start \(r_1\ge r_0\). The maps \(\epsilon\) are the degree-object isomorphisms induced by
equality of page indices; for a finite restart take \(N\in\mathbf N\). Composition \(a;b\)
means first \(a\), then \(b\).

\[
F_*(R_{r_1}E)=R_{r_1}(F_*E).
\]

Source: derived here.
-/
theorem mapSpectralSequence_restrictStart
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) :
    F.mapSpectralSequence (E.restrictStart h) =
      (F.mapSpectralSequence E).restrictStart h := rfl

/-- **Original mapped page morphisms commute with a change of starting page**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms and homology.
Let \(E\) start at \(r_0\), let \(p\) be a degree, and write \(R_{r_1}\) for restriction to a
start \(r_1\ge r_0\). The maps \(\epsilon\) are the degree-object isomorphisms induced by
equality of page indices; for a finite restart take \(N\in\mathbf N\). Let \(\varphi:E\to
E^{\prime}\) be a spectral-sequence morphism. Composition \(a;b\) means first \(a\), then \(b\).

\[
F_*(R_{r_1}\varphi)=R_{r_1}(F_*\varphi).
\]

Source: derived here.
-/
theorem mapSpectralSequenceMap_restrictStart
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    {E E' : SpectralSequence C c r₀} (φ : E ⟶ E') (h : r₀ ≤ r₁) :
    F.mapSpectralSequenceMap (SpectralSequence.restrictStartMap φ h) =
      SpectralSequence.restrictStartMap (F.mapSpectralSequenceMap φ) h := rfl

/-- **Coefficient transformations retain the same components after restricting the start**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms and homology.
Let \(E\) start at \(r_0\), let \(p\) be a degree, and write \(R_{r_1}\) for restriction to a
start \(r_1\ge r_0\). The maps \(\epsilon\) are the degree-object isomorphisms induced by
equality of page indices; for a finite restart take \(N\in\mathbf N\). Also let \(G:C\to D\)
preserve zero morphisms and homology, and let \(\tau:F\to G\) be a natural transformation;
\(\tau_*\) is its induced page morphism. Composition \(a;b\) means first \(a\), then \(b\).

\[
\tau_*(R_{r_1}E)=R_{r_1}(\tau_*E).
\]

Source: derived here.
-/
theorem mapSpectralSequenceNatTrans_restrictStart
    (τ : F ⟶ G) (E : SpectralSequence C c r₀) (h : r₀ ≤ r₁) :
    mapSpectralSequenceNatTrans τ (E.restrictStart h) =
      SpectralSequence.restrictStartMap (mapSpectralSequenceNatTrans τ E) h := rfl

end CategoryTheory.Functor

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- **Target transport preserves the original comparison between two equal page indices**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms and homology.
Let \(E\) start at \(r_0\), let \(p\) be a degree, and write \(R_{r_1}\) for restriction to a
start \(r_1\ge r_0\). The maps \(\epsilon\) are the degree-object isomorphisms induced by
equality of page indices; for a finite restart take \(N\in\mathbf N\). Take equal indices
\(r=s\) with \(r\ge r_0\). Composition \(a;b\) means first \(a\), then \(b\).

\[
F(\epsilon^E_{p;r=s})=\epsilon^{F_*E}_{p;r=s}.
\]

Source: derived here.
-/
theorem nativeTargetPageXIsoOfEq_hom
    (E : SpectralSequence C c r₀) (pq : κ) (r s : ℤ) (h : r = s) (hr : r₀ ≤ r) :
    F.map (E.pageXIsoOfEq pq r s h hr).hom =
      ((F.mapSpectralSequence E).pageXIsoOfEq pq r s h hr).hom := by
  cases h
  simp only [pageXIsoOfEq, eqToIso_refl, Iso.refl_hom, F.map_id]

/-- **Initial-page arithmetic chart of a finite restart preserves target coefficients**

Let \(C,D\) be abelian categories, and let \(F:C\to D\) preserve zero morphisms and homology.
Let \(E\) start at \(r_0\), let \(p\) be a degree, and write \(R_{r_1}\) for restriction to a
start \(r_1\ge r_0\). The maps \(\epsilon\) are the degree-object isomorphisms induced by
equality of page indices; for a finite restart take \(N\in\mathbf N\). Composition \(a;b\)
means first \(a\), then \(b\).

\[
F(\epsilon^E_{N,0})=\epsilon^{F_*E}_{N,0}.
\]

Source: derived here.
-/
theorem nativeTargetRestartInitialPageXIso_hom
    (E : SpectralSequence C c r₀) (pq : κ) (N : ℕ) :
    F.map (nativeRestartPageXIso E pq N 0).hom =
      (nativeRestartPageXIso (F.mapSpectralSequence E) pq N 0).hom := by
  simpa only [nativeRestartPageXIso] using
    nativeTargetPageXIsoOfEq_hom F E pq ((r₀ + (N : ℤ)) + (0 : ℕ))
      (r₀ + ((N + 0 : ℕ) : ℤ)) (by omega) (by omega)

end CategoryTheory.SpectralSequence
