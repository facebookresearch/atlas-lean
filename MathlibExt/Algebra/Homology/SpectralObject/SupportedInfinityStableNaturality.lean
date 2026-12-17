/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.StableWindowNaturality
public import MathlibExt.Algebra.Homology.SpectralObjectPageMap
public import MathlibExt.Algebra.Homology.SpectralSequence.SupportedIntegerInfinityNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.NativeSpectralSequenceMap

/-!
# Naturality of the supported native infinity-to-stable-interval comparison

Initial support bounds the stationary page of an integer cohomological
spectral object. Zero outside intervals then give the native lower and
upper endpoint comparisons with the full stable interval. The same
three-factor comparison is natural under every spectral-object map.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence
open CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
  (Y : SpectralObject C EInt) [Y.HasSpectralSequence coreE₂Cohomological]

/-- **Original native finite-page window chart.** Let \(C\) be abelian, and let \(Y\) be a spectral
object indexed by the extended integers \(\widehat{\mathbb Z}\) with \(\bot,\top\), admitting
its native cohomological sequence \(E(Y)\) starting at page two. Write \(H_Y^n(i,j)\) for
interval cohomology and \(E_Y^n(l,i,j,u)\) for the native homology of \(H_Y^{n-1}(j,u)\to
H_Y^n(i,j)\to H_Y^{n+1}(l,i)\).

For \(r\ge2\) and \(p,q\in\mathbb Z\), put \(n=p+q\). The four cuts are the native cohomological
recipe's original cuts.

\(\chi_Y^{r,p,q}:E_r^{p,q}(Y)\cong E_Y^n(q-r+2,q,q+1,q+r-1).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
def supportedNativePageWindowIso (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (Y.E₂SpectralSequence.page r hr).X (p, q) ≅
      Y.E (homOfLE (show ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) by simp; omega))
        (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
        (homOfLE (show ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) by simp; omega))
        (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega) :=
  Y.spectralSequencePageXIso coreE₂Cohomological r hr (p, q)
    ((q - r + 2 : ℤ) : EInt) (q : EInt) ((q + 1 : ℤ) : EInt)
    ((q + r - 1 : ℤ) : EInt) rfl rfl rfl rfl
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) (by omega)

/-- **Supported native infinity stable-interval comparison.** Let \(C\) be abelian, and let \(Y\) be
a spectral object indexed by the extended integers \(\widehat{\mathbb Z}\) with \(\bot,\top\),
admitting its native cohomological sequence \(E(Y)\) starting at page two. Write \(H_Y^n(i,j)\)
for interval cohomology and \(E_Y^n(l,i,j,u)\) for the native homology of \(H_Y^{n-1}(j,u)\to
H_Y^n(i,j)\to H_Y^{n+1}(l,i)\). Assume \(C\) is locally small and well-powered and has wide
pullbacks and coproducts at its hom universe.

Take \(a,p,q\in\mathbb Z\), \(p\ge0\), \(q\ge a\), \(n=p+q\), and \(r=2+n-a\). Require
\(E_2^{i,j}(V)=0\) when \(i<0\) or \(j<a\), and both \(H_V^{n+1}(\bot,q-r+2)=0\) and
\(H_V^{n-1}(q+r-1,\top)=0\), for every spectral object \(V\) indicated below. Apply these
conditions to \(V=Y\). The comparison is the original infinity restart, zero-tail finite-page
comparison, page window chart and native endpoint maps.

\(\nu_Y^{p,q}(a):E_\infty^{p,q}(Y)\cong E_Y^n(\bot,q,q+1,\top).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
def supportedNativeInfinityStableIso (a p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q)
    (hNeg : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((Y.E₂SpectralSequence.page 2).X pq))
    (hLow : ∀ pq : ℤ × ℤ, pq.2 < a → IsZero ((Y.E₂SpectralSequence.page 2).X pq))
    (hL : IsZero ((Y.H (p + q + 1)).obj
      (mk₁ (homOfLE (show
        (⊥ : EInt) ≤ ((q - (2 + ((p + q - a).toNat : ℤ)) + 2 : ℤ) : EInt) from bot_le)))))
    (hU : IsZero ((Y.H (p + q - 1)).obj
      (mk₁ (homOfLE (show
        ((q + (2 + ((p + q - a).toNat : ℤ)) - 1 : ℤ) : EInt) ≤ (⊤ : EInt) from le_top))))) :
    nativeInfinityPage Y.E₂SpectralSequence (p, q) ≅
      Y.stableIntervalObj (p + q) (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp) :=
  Y.E₂SpectralSequence.supportedIntegerInfinityIso a hNeg hLow p q hp hq ≪≫
    Y.supportedNativePageWindowIso ((2 + ((p + q - a).toNat : ℤ))) (by omega) p q ≪≫
    Y.stableWindowIntervalIso (p + q)
      (show ((q - (2 + ((p + q - a).toNat : ℤ)) + 2 : ℤ) : EInt) ≤ (q : EInt) by simp; omega)
      (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
      (show ((q + 1 : ℤ) : EInt) ≤ ((q + (2 + ((p + q - a).toNat : ℤ)) - 1 : ℤ) : EInt) by
        simp; omega) hL hU

variable {Y} {Z : SpectralObject C EInt} [Z.HasSpectralSequence coreE₂Cohomological]

unseal SpectralObject.spectralSequence in
/-- **Original finite-page window morphism square.** Let \(C\) be abelian, and let \(Y\) be a
spectral object indexed by the extended integers \(\widehat{\mathbb Z}\) with \(\bot,\top\),
admitting its native cohomological sequence \(E(Y)\) starting at page two. Write \(H_Y^n(i,j)\)
for interval cohomology and \(E_Y^n(l,i,j,u)\) for the native homology of \(H_Y^{n-1}(j,u)\to
H_Y^n(i,j)\to H_Y^{n+1}(l,i)\). Let \(Z\) be another such spectral object and \(\phi:Y\to Z\) a
spectral-object morphism.

For \(r\ge2\), \(p,q\in\mathbb Z\), \(n=p+q\), \(l=q-r+2\), and \(u=q+r-1\), let
\(\varphi_\phi:E(Y)\to E(Z)\) be the native sequence map and \(\chi\) the original page-window
charts.

\((\varphi_\phi)_r^{p,q}\gg\chi_Z^{r,p,q}=\chi_Y^{r,p,q}\gg E^n(\phi)_{l,q,q+1,u}.\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem supportedNativePageWindowIso_naturality (φ : Y ⟶ Z)
    (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    ((φ.nativeSpectralSequenceMap coreE₂Cohomological).hom r hr).f (p, q) ≫
        (Z.supportedNativePageWindowIso r hr p q).hom =
      (Y.supportedNativePageWindowIso r hr p q).hom ≫
        Hom.EMap φ
          (homOfLE (show ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) by simp; omega))
          (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
          (homOfLE (show ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) by simp; omega))
          (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega) := by
  simpa only [Hom.nativeSpectralSequenceMap_hom, supportedNativePageWindowIso,
    Hom.pageMapComponent] using Hom.spectralSequencePageMap_f φ coreE₂Cohomological r hr (p, q)

/-- **Supported infinity stable-interval morphism square.** Let \(C\) be abelian, and let \(Y\) be a
spectral object indexed by the extended integers \(\widehat{\mathbb Z}\) with \(\bot,\top\),
admitting its native cohomological sequence \(E(Y)\) starting at page two. Write \(H_Y^n(i,j)\)
for interval cohomology and \(E_Y^n(l,i,j,u)\) for the native homology of \(H_Y^{n-1}(j,u)\to
H_Y^n(i,j)\to H_Y^{n+1}(l,i)\). Assume \(C\) is locally small and well-powered and has wide
pullbacks and coproducts at its hom universe. Let \(Z\) be another such spectral object and
\(\phi:Y\to Z\).

Take \(a,p,q\in\mathbb Z\), \(p\ge0\), \(q\ge a\), \(n=p+q\), and \(r=2+n-a\). Require
\(E_2^{i,j}(V)=0\) when \(i<0\) or \(j<a\), and both \(H_V^{n+1}(\bot,q-r+2)=0\) and
\(H_V^{n-1}(q+r-1,\top)=0\), for every spectral object \(V\) indicated below. Apply all support
and both outside-zero conditions separately to \(V=Y\) and \(V=Z\). Let \(\nu_Y,\nu_Z\) be their
computed native infinity stable-interval comparisons and \(\varphi_\phi\) the native sequence
map.

\(E_\infty(\varphi_\phi)^{p,q}\gg\nu_Z^{p,q}(a)=\nu_Y^{p,q}(a)\gg E^n(\phi)_{\bot,q,q+1,\top}.\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem supportedNativeInfinityStableIso_naturality (φ : Y ⟶ Z)
    (a p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q)
    (hNegY : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((Y.E₂SpectralSequence.page 2).X pq))
    (hLowY : ∀ pq : ℤ × ℤ, pq.2 < a → IsZero ((Y.E₂SpectralSequence.page 2).X pq))
    (hNegZ : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((Z.E₂SpectralSequence.page 2).X pq))
    (hLowZ : ∀ pq : ℤ × ℤ, pq.2 < a → IsZero ((Z.E₂SpectralSequence.page 2).X pq))
    (hLY : IsZero ((Y.H (p + q + 1)).obj
      (mk₁ (homOfLE (show
        (⊥ : EInt) ≤ ((q - (2 + ((p + q - a).toNat : ℤ)) + 2 : ℤ) : EInt) from bot_le)))))
    (hUY : IsZero ((Y.H (p + q - 1)).obj
      (mk₁ (homOfLE (show
        ((q + (2 + ((p + q - a).toNat : ℤ)) - 1 : ℤ) : EInt) ≤ (⊤ : EInt) from le_top)))))
    (hLZ : IsZero ((Z.H (p + q + 1)).obj
      (mk₁ (homOfLE (show
        (⊥ : EInt) ≤ ((q - (2 + ((p + q - a).toNat : ℤ)) + 2 : ℤ) : EInt) from bot_le)))))
    (hUZ : IsZero ((Z.H (p + q - 1)).obj
      (mk₁ (homOfLE (show
        ((q + (2 + ((p + q - a).toNat : ℤ)) - 1 : ℤ) : EInt) ≤ (⊤ : EInt) from le_top))))) :
    nativeInfinityMap (φ.nativeSpectralSequenceMap coreE₂Cohomological) (p, q) ≫
        (Z.supportedNativeInfinityStableIso a p q hp hq hNegZ hLowZ hLZ hUZ).hom =
      (Y.supportedNativeInfinityStableIso a p q hp hq hNegY hLowY hLY hUY).hom ≫
        Hom.EMap φ (homOfLE (show (⊥ : EInt) ≤ (q : EInt) from bot_le))
          (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
          (homOfLE (show ((q + 1 : ℤ) : EInt) ≤ (⊤ : EInt) from le_top))
          (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega) := by
  let r := (2 + ((p + q - a).toNat : ℤ))
  let eY := Y.E₂SpectralSequence.supportedIntegerInfinityIso a hNegY hLowY p q hp hq
  let eZ := Z.E₂SpectralSequence.supportedIntegerInfinityIso a hNegZ hLowZ p q hp hq
  let fY := Y.supportedNativePageWindowIso r (by dsimp only [r]; omega) p q
  let fZ := Z.supportedNativePageWindowIso r (by dsimp only [r]; omega) p q
  have hli : ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) := by simp; dsimp only [r]; omega
  have hij : (q : EInt) ≤ ((q + 1 : ℤ) : EInt) := by simp
  have hju : ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) := by
    simp; dsimp only [r]; omega
  let gY := Y.stableWindowIntervalIso (p + q) hli hij hju hLY hUY
  let gZ := Z.stableWindowIntervalIso (p + q) hli hij hju hLZ hUZ
  have h₀ := supportedIntegerInfinityIso_naturality
    (φ.nativeSpectralSequenceMap coreE₂Cohomological)
    a hNegY hLowY hNegZ hLowZ p q hp hq
  have h₁ := supportedNativePageWindowIso_naturality φ r (by dsimp only [r]; omega) p q
  have h₂ := stableWindowIntervalIso_naturality φ (p + q) hli hij hju hLY hUY hLZ hUZ
  change nativeInfinityMap (φ.nativeSpectralSequenceMap coreE₂Cohomological) (p, q) ≫
      (eZ.hom ≫ fZ.hom ≫ gZ.hom) = (eY.hom ≫ fY.hom ≫ gY.hom) ≫ _
  calc
    _ = (nativeInfinityMap (φ.nativeSpectralSequenceMap coreE₂Cohomological) (p, q) ≫
        eZ.hom) ≫ fZ.hom ≫ gZ.hom := by simp only [Category.assoc]
    _ = (eY.hom ≫ ((φ.nativeSpectralSequenceMap coreE₂Cohomological).hom r
        (by dsimp only [r]; omega)).f (p, q)) ≫ fZ.hom ≫ gZ.hom := by rw [h₀]
    _ = eY.hom ≫ (((φ.nativeSpectralSequenceMap coreE₂Cohomological).hom r
        (by dsimp only [r]; omega)).f (p, q) ≫ fZ.hom) ≫ gZ.hom := by
      simp only [Category.assoc]
    _ = eY.hom ≫ (fY.hom ≫ Hom.EMap φ (homOfLE hli) (homOfLE hij) (homOfLE hju)
        (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega)) ≫ gZ.hom := by rw [h₁]
    _ = eY.hom ≫ fY.hom ≫ (Hom.EMap φ (homOfLE hli) (homOfLE hij) (homOfLE hju)
        (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega) ≫ gZ.hom) := by
      simp only [Category.assoc]
    _ = _ := by rw [h₂]; simp only [Category.assoc]

end CategoryTheory.Abelian.SpectralObject
