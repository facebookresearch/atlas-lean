/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.StableIntervalGraded
public import Mathlib.Algebra.Homology.SpectralObject.EpiMono

/-!
# Native endpoint padding of actual spectral-object windows
Graph: new
Place: CategoryTheory/homological-algebra/complexes-and-homology

An actual spectral-object window identifies with its endpoint interval
when both omitted outer intervals vanish. Both comparison maps are the
native indexing maps on E. The existing native endpoint image quotient
then identifies the same window with its image cokernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe v u w

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {D : Type u} [Category.{v} D] [Abelian D]
variable {ι : Type w} [Preorder ι] [OrderBot ι] [OrderTop ι]
variable (Y : SpectralObject D ι)

/-- Padding an actual window to the endpoints is an isomorphism when the
omitted left interval in degree `n + 1` and right interval in degree `n - 1`
are zero. Both comparisons are the native spectral-object indexing maps. -/
def finiteIntervalPaddingIso
    (n : ℤ) {i₀ i₁ i₂ i₃ : ι}
    (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    (hleft : IsZero ((Y.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)))))
    (hright : IsZero ((Y.H (n - 1)).obj (mk₁ (homOfLE (le_top : i₃ ≤ (⊤ : ι)))))) :
    Y.E (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
        (n - 1) n (n + 1) (by omega) (by omega) ≅
      Y.stableIntervalObj n h₁₂ :=
  (Y.isoMapFourδ₁Toδ₀' (⊥ : ι) i₀ i₁ i₂ i₃
    bot_le h₀₁ h₁₂ h₂₃ (n - 1) n (n + 1) hleft (by omega) (by omega)).symm ≪≫
  Y.isoMapFourδ₄Toδ₃' (⊥ : ι) i₁ i₂ i₃ (⊤ : ι)
    bot_le h₁₂ h₂₃ le_top (n - 1) n (n + 1) hright (by omega) (by omega)

/-- An endpoint-stable actual window is the quotient of its two actual
images in the full endpoint object. -/
def finiteIntervalImageCokernelIso
    (n : ℤ) {i₀ i₁ i₂ i₃ : ι}
    (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
    (hleft : IsZero ((Y.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)))))
    (hright : IsZero ((Y.H (n - 1)).obj (mk₁ (homOfLE (le_top : i₃ ≤ (⊤ : ι)))))) :
    Y.E (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
        (n - 1) n (n + 1) (by omega) (by omega) ≅
      cokernel (Y.stableIntervalImageMap n h₁₂) :=
  Y.finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃ hleft hright ≪≫
    Y.stableIntervalImageCokernelIso n h₁₂

end CategoryTheory.Abelian.SpectralObject

end
