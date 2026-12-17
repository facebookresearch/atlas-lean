/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.EpiMono
public import MathlibExt.Algebra.Homology.SpectralObject.StableIntervalGraded
import Mathlib.Tactic

/-!
# Comparing a spectral window with the full stable interval

A zero lower outside interval in degree n+1 and a zero upper outside
interval in degree n-1 identify an actual four-cut spectral value with
the full stable interval. The comparison is the inverse lower-end map
followed by the upper-end map supplied by Mathlib's spectral-object API.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v w

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I] [OrderBot I] [OrderTop I] (Y : SpectralObject C I)

/-- **Full stable interval of a vanishing-outside window.** For cuts
$l\le i\le j\le u$, assume $H_Y^{n+1}(\bot,l)=0$ and $H_Y^{n-1}(u,\top)=0$.
The native lower and upper endpoint maps then give
$E_Y^n(l,i,j,u)\cong E_Y^n(\bot,i,j,\top)$.

Source: derived here. -/
def stableWindowIntervalIso (n : ℤ) {l i j u : I}
    (hli : l ≤ i) (hij : i ≤ j) (hju : j ≤ u)
    (hL : IsZero ((Y.H (n + 1)).obj (mk₁ (homOfLE (show (⊥ : I) ≤ l from bot_le)))))
    (hU : IsZero ((Y.H (n - 1)).obj (mk₁ (homOfLE (show u ≤ (⊤ : I) from le_top))))) :
    Y.E (homOfLE hli) (homOfLE hij) (homOfLE hju) (n - 1) n (n + 1)
        (by omega) (by omega) ≅ Y.stableIntervalObj n hij := by
  let eL := Y.isoMapFourδ₁Toδ₀' (⊥ : I) l i j u bot_le hli hij hju
    (n - 1) n (n + 1) hL (by omega) (by omega)
  let eU := Y.isoMapFourδ₄Toδ₃' (⊥ : I) i j u (⊤ : I) bot_le hij hju le_top
    (n - 1) n (n + 1) hU (by omega) (by omega)
  simpa only [stableIntervalObj, stableIntervalLeft, stableIntervalMiddle,
    stableIntervalRight] using eL.symm ≪≫ eU

/-- **Window value as an abutment grade.** The same actual window is the cokernel
of the two adjacent full-interval image terms, through the native endpoint maps
and the existing image-cokernel comparison.

Source: derived here. -/
def stableWindowGradeIso (n : ℤ) {l i j u : I}
    (hli : l ≤ i) (hij : i ≤ j) (hju : j ≤ u)
    (hL : IsZero ((Y.H (n + 1)).obj (mk₁ (homOfLE (show (⊥ : I) ≤ l from bot_le)))))
    (hU : IsZero ((Y.H (n - 1)).obj (mk₁ (homOfLE (show u ≤ (⊤ : I) from le_top))))) :
    Y.E (homOfLE hli) (homOfLE hij) (homOfLE hju) (n - 1) n (n + 1)
        (by omega) (by omega) ≅ cokernel (Y.stableIntervalImageMap n hij) :=
  Y.stableWindowIntervalIso n hli hij hju hL hU ≪≫ Y.stableIntervalImageCokernelIso n hij

/-- **Full first-interval map from a zero outside interval.** If
$H_Y^{n-1}(g)=H_Y^n(g)=0$, the original interval map
$H_Y^n(f)\to H_Y^n(fg)$ is an isomorphism. Its mono and epi properties follow
from the two adjacent exact complexes of the same spectral object.

Source: derived here. -/
theorem stableWindowFirstIntervalMap_isIso (n : ℤ) {i j k : I}
    (f : i ⟶ j) (g : j ⟶ k) (fg : i ⟶ k) (hfg : f ≫ g = fg)
    (h0 : IsZero ((Y.H (n - 1)).obj (mk₁ g)))
    (h1 : IsZero ((Y.H n).obj (mk₁ g))) :
    IsIso ((Y.H n).map (twoδ₂Toδ₁ f g fg hfg)) := by
  letI : Mono ((Y.H n).map (twoδ₂Toδ₁ f g fg hfg)) :=
    (Y.exact₁ f g fg hfg (n - 1) n (by omega)).mono_g (h0.eq_zero_of_src _)
  letI : Epi ((Y.H n).map (twoδ₂Toδ₁ f g fg hfg)) :=
    (Y.exact₂ f g fg hfg n).epi_f (h1.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi _

end CategoryTheory.Abelian.SpectralObject
