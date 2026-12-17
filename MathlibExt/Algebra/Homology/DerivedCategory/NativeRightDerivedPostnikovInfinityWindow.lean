/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovSupport
public import MathlibExt.Algebra.Homology.SpectralObject.StableWindowInterval
public import MathlibExt.Algebra.Homology.SpectralSequence.SupportedIntegerInfinity
import Mathlib.Tactic

/-!
# The original Postnikov infinity window

The actual second-page interval of the right-derived Postnikov spectral
sequence vanishes in negative first degree and below the original input
bound. On p+q=n, page n-a+2 has zero lower and upper outside intervals.
The native endpoint maps identify that page with the full stable
interval, and the genuine infinity restart returns to the same original
integer-indexed spectral sequence.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian CategoryTheory.Abelian.SpectralObject
open CategoryTheory.SpectralSequence

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- **Negative first-degree second page.** The actual page-two interval has
lower cut $q$, so degree $p+q<q$ forces its right-derived cohomology to vanish.

Source: derived here. -/
theorem nativeRightDerivedPostnikov_initial_negative
    (X : DerivedCategory.Plus C) (p q : ℤ) (hp : p < 0) :
    IsZero (((F.nativeRightDerivedPostnikovSpectralSequence X).page 2 (by decide)).X
      (p, q)) := by
  let Y := F.nativeRightDerivedPostnikovSpectralObject X
  have e := Y.spectralSequenceFirstPageXIso coreE₂Cohomological (p, q)
    (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl (p + q) rfl
  have h : IsZero ((Y.H (p + q)).obj
      (mk₁ (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)))) :=
    F.nativeRightDerivedPostnikov_H_isZero_of_degree_lt X
      (q : EInt) ((q + 1 : ℤ) : EInt) (by simp) (p + q)
      (by simpa using (show p + q < q by omega))
  exact h.of_iso e

/-- **Second-page support from the original lower bound.** If $X$ starts in
degree $a$, an adjacent interval with $q<a$ lies entirely below that bound.

Source: derived here. -/
theorem nativeRightDerivedPostnikov_initial_below
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hq : q < a) :
    IsZero (((F.nativeRightDerivedPostnikovSpectralSequence X).page 2 (by decide)).X
      (p, q)) := by
  let Y := F.nativeRightDerivedPostnikovSpectralObject X
  have e := Y.spectralSequenceFirstPageXIso coreE₂Cohomological (p, q)
    (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl (p + q) rfl
  have h : IsZero ((Y.H (p + q)).obj
      (mk₁ (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)))) :=
    F.nativeRightDerivedPostnikov_H_isZero_of_upper_le X a
      (q : EInt) ((q + 1 : ℤ) : EInt) (by simp)
      (by simpa using (show q + 1 ≤ a by omega)) (p + q)
  exact h.of_iso e

/-- **Actual integer page as its spectral window.** At every $r\ge2$, the
original Postnikov page term is its native four-cut interval
$q-r+2,q,q+1,q+r-1$ in total degree $p+q$.

Source: derived here. -/
def nativeRightDerivedPostnikovPageWindowIso
    (X : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    ((F.nativeRightDerivedPostnikovSpectralSequence X).page r hr).X (p, q) ≅
      (F.nativeRightDerivedPostnikovSpectralObject X).E
        (homOfLE (show ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) by simp; omega))
        (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
        (homOfLE (show ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) by simp; omega))
        (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega) :=
  (F.nativeRightDerivedPostnikovSpectralObject X).spectralSequencePageXIso
    coreE₂Cohomological r hr (p, q)
    ((q - r + 2 : ℤ) : EInt) (q : EInt) ((q + 1 : ℤ) : EInt)
    ((q + r - 1 : ℤ) : EInt) rfl rfl rfl rfl
    (p + q - 1) (p + q) (p + q + 1) rfl (by omega) (by omega)

/-- **Stable full interval on a bounded total diagonal.** For $p\ge0$ and $q\ge a$,
the lower outside interval of page $n-a+2$ lies below $a$ and the upper outside
interval lies above $n=p+q$. The native endpoint maps therefore identify that
actual page with the full stable interval at cuts $q,q+1$.

Source: derived here. -/
def nativeRightDerivedPostnikovStableWindowIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    ((F.nativeRightDerivedPostnikovSpectralSequence X).page
        (2 + ((p + q - a).toNat : ℤ)) (by omega)).X (p, q) ≅
      (F.nativeRightDerivedPostnikovSpectralObject X).stableIntervalObj (p + q)
        (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp) := by
  let r : ℤ := 2 + ((p + q - a).toNat : ℤ)
  let Y := F.nativeRightDerivedPostnikovSpectralObject X
  have hli : ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) := by simp; dsimp only [r]; omega
  have hij : (q : EInt) ≤ ((q + 1 : ℤ) : EInt) := by simp
  have hju : ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) := by
    simp; dsimp only [r]; omega
  have hL : IsZero ((Y.H (p + q + 1)).obj
      (mk₁ (homOfLE (show (⊥ : EInt) ≤ ((q - r + 2 : ℤ) : EInt) from bot_le)))) :=
    F.nativeRightDerivedPostnikov_H_isZero_of_upper_le X a
      (⊥ : EInt) ((q - r + 2 : ℤ) : EInt) bot_le
      (by simp; dsimp only [r]; omega) (p + q + 1)
  have hU : IsZero ((Y.H (p + q - 1)).obj
      (mk₁ (homOfLE (show ((q + r - 1 : ℤ) : EInt) ≤ (⊤ : EInt) from le_top)))) :=
    F.nativeRightDerivedPostnikov_H_isZero_of_degree_lt X
      ((q + r - 1 : ℤ) : EInt) (⊤ : EInt) le_top (p + q - 1)
      (by simp; dsimp only [r]; omega)
  exact F.nativeRightDerivedPostnikovPageWindowIso X r (by dsimp only [r]; omega) p q ≪≫
    Y.stableWindowIntervalIso (p + q) hli hij hju hL hU

section Infinity

variable [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D]

/-- **Infinity of the same original Postnikov sequence.** Actual second-page
support proves zero tail differentials, so the genuine infinity term is the
original integer page $n-a+2$.

Source: derived here. -/
def nativeRightDerivedPostnikovInfinityPageIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (p, q) ≅
      ((F.nativeRightDerivedPostnikovSpectralSequence X).page
        (2 + ((p + q - a).toNat : ℤ)) (by omega)).X (p, q) :=
  supportedIntegerInfinityIso (F.nativeRightDerivedPostnikovSpectralSequence X) a
    (fun i hi => F.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
    (fun j hj => F.nativeRightDerivedPostnikov_initial_below X a j.1 j.2 hj) p q hp hq

/-- **Original infinity as the full stable interval.** The genuine infinity
term of the original Postnikov sequence is its full stable interval in degree
$p+q$, through the native restart and endpoint maps.

Source: derived here. -/
def nativeRightDerivedPostnikovInfinityStableIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (p, q) ≅
      (F.nativeRightDerivedPostnikovSpectralObject X).stableIntervalObj (p + q)
        (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp) :=
  F.nativeRightDerivedPostnikovInfinityPageIso X a p q hp hq ≪≫
    F.nativeRightDerivedPostnikovStableWindowIso X a p q hp hq

/-- **Original infinity as a full-interval image grade.** The same infinity
object is the cokernel of the original full-interval image transition at
$q\to q+1$, without a replacement spectral sequence or supplied grade isomorphism.

Source: derived here. -/
def nativeRightDerivedPostnikovInfinityImageGradeIso
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (p, q) ≅
      cokernel ((F.nativeRightDerivedPostnikovSpectralObject X).stableIntervalImageMap
        (p + q) (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)) :=
  F.nativeRightDerivedPostnikovInfinityStableIso X a p q hp hq ≪≫
    (F.nativeRightDerivedPostnikovSpectralObject X).stableIntervalImageCokernelIso
      (p + q) (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)

/-- **Negative original infinity terms.** The actual initial negative first-degree
vanishing passes to the genuine infinity quotient of the same sequence.

Source: derived here. -/
theorem nativeRightDerivedPostnikovInfinity_negative
    (X : DerivedCategory.Plus C) (p q : ℤ) (hp : p < 0) :
    IsZero (nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (p, q)) :=
  integerInfinity_isZero_of_initial (F.nativeRightDerivedPostnikovSpectralSequence X)
    (p, q) (F.nativeRightDerivedPostnikov_initial_negative X p q hp)

/-- **Original infinity below the input support.** The actual lower second-degree
support also holds on genuine infinity.

Source: derived here. -/
theorem nativeRightDerivedPostnikovInfinity_below
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] (p q : ℤ) (hq : q < a) :
    IsZero (nativeInfinityPage (F.nativeRightDerivedPostnikovSpectralSequence X) (p, q)) :=
  integerInfinity_isZero_of_initial (F.nativeRightDerivedPostnikovSpectralSequence X)
    (p, q) (F.nativeRightDerivedPostnikov_initial_below X a p q hq)

end Infinity

end CategoryTheory.Functor
