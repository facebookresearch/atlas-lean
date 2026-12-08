/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.EndpointOuterMaps
public import MathlibExt.Algebra.Homology.SpectralObject.StabilizedPageComparison

/-!
# Mixed-width windows and their actual endpoint maps

The native page cycle window has lower width `r+1` and upper width `r`.
Its endpoint chart uses the next page's lower bound and the current
page's upper bound. Changing one width uses the actual native window
map and retains the endpoint chart by its original representative
equation.

These maps are isomorphisms when both windows satisfy the stated
omitted-interval bounds. No cycle inclusion or homology projection is
assumed invertible.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C] (X : SpectralObject C EInt)

/-- The earned endpoint chart for a native window with independent lower and upper widths. -/
def windowEndpointIso (n a ℓ u : ℤ) (hℓ : 1 ≤ ℓ) (hu : 1 ≤ u)
    (hleft : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - ℓ : ℤ) : EInt))))))
    (hright : IsZero ((X.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((a + u - 1 : ℤ) : EInt) ≤ ⊤))))) :
    X.windowE n a ℓ u hℓ hu ≅
      X.stableIntervalObj n (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp) :=
  X.finiteIntervalPaddingIso n
    (show ((a - ℓ : ℤ) : EInt) ≤ ((a - 1 : ℤ) : EInt) by simp; omega)
    (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp)
    (show (a : EInt) ≤ ((a + u - 1 : ℤ) : EInt) by simp; omega) hleft hright

/-- The actual native window map commutes with the two mixed-width endpoint charts. -/
@[reassoc]
theorem windowMap_endpoint (n a ℓ u ℓ' u' : ℤ)
    (hℓ : 1 ≤ ℓ) (hu : 1 ≤ u) (hℓ' : 1 ≤ ℓ') (hu' : 1 ≤ u')
    (hℓ'ℓ : ℓ' ≤ ℓ) (huu' : u ≤ u')
    (hleft : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - ℓ : ℤ) : EInt))))))
    (hright : IsZero ((X.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((a + u - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hleft' : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - ℓ' : ℤ) : EInt))))))
    (hright' : IsZero ((X.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((a + u' - 1 : ℤ) : EInt) ≤ ⊤))))) :
    X.windowMap n a ℓ u ℓ' u' hℓ hu hℓ' hu' hℓ'ℓ huu' ≫
        (X.windowEndpointIso n a ℓ' u' hℓ' hu' hleft' hright').hom =
      (X.windowEndpointIso n a ℓ u hℓ hu hleft hright).hom :=
  X.endpointOuterMap_padding n
    (show ((a - ℓ : ℤ) : EInt) ≤ ((a - 1 : ℤ) : EInt) by simp; omega)
    (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp)
    (show (a : EInt) ≤ ((a + u - 1 : ℤ) : EInt) by simp; omega)
    (show ((a - ℓ' : ℤ) : EInt) ≤ ((a - 1 : ℤ) : EInt) by simp; omega)
    (show (a : EInt) ≤ ((a + u' - 1 : ℤ) : EInt) by simp; omega)
    (show ((a - ℓ : ℤ) : EInt) ≤ ((a - ℓ' : ℤ) : EInt) by simp; omega)
    (show ((a + u - 1 : ℤ) : EInt) ≤ ((a + u' - 1 : ℤ) : EInt) by simp; omega)
    hleft hright hleft' hright'

/-- The actual window-width map is the isomorphism earned by its endpoint chart equation. -/
def windowEndpointMapIso (n a ℓ u ℓ' u' : ℤ)
    (hℓ : 1 ≤ ℓ) (hu : 1 ≤ u) (hℓ' : 1 ≤ ℓ') (hu' : 1 ≤ u')
    (hℓ'ℓ : ℓ' ≤ ℓ) (huu' : u ≤ u')
    (hleft : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - ℓ : ℤ) : EInt))))))
    (hright : IsZero ((X.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((a + u - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hleft' : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - ℓ' : ℤ) : EInt))))))
    (hright' : IsZero ((X.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((a + u' - 1 : ℤ) : EInt) ≤ ⊤))))) :
    X.windowE n a ℓ u hℓ hu ≅ X.windowE n a ℓ' u' hℓ' hu' :=
  X.windowEndpointIso n a ℓ u hℓ hu hleft hright ≪≫
    (X.windowEndpointIso n a ℓ' u' hℓ' hu' hleft' hright').symm

/-- The homomorphism of the earned width comparison is exactly the original native window map. -/
@[reassoc]
theorem windowEndpointMapIso_hom (n a ℓ u ℓ' u' : ℤ)
    (hℓ : 1 ≤ ℓ) (hu : 1 ≤ u) (hℓ' : 1 ≤ ℓ') (hu' : 1 ≤ u')
    (hℓ'ℓ : ℓ' ≤ ℓ) (huu' : u ≤ u')
    (hleft : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - ℓ : ℤ) : EInt))))))
    (hright : IsZero ((X.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((a + u - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hleft' : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - ℓ' : ℤ) : EInt))))))
    (hright' : IsZero ((X.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((a + u' - 1 : ℤ) : EInt) ≤ ⊤))))) :
    (X.windowEndpointMapIso n a ℓ u ℓ' u' hℓ hu hℓ' hu' hℓ'ℓ huu'
      hleft hright hleft' hright').hom =
      X.windowMap n a ℓ u ℓ' u' hℓ hu hℓ' hu' hℓ'ℓ huu' := by
  apply (cancel_mono (X.windowEndpointIso n a ℓ' u' hℓ' hu' hleft' hright').hom).1
  simp only [windowEndpointMapIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [X.windowMap_endpoint]

/-- The original window map is invertible under the two sets of omitted-interval bounds. -/
theorem windowMap_isIso (n a ℓ u ℓ' u' : ℤ)
    (hℓ : 1 ≤ ℓ) (hu : 1 ≤ u) (hℓ' : 1 ≤ ℓ') (hu' : 1 ≤ u')
    (hℓ'ℓ : ℓ' ≤ ℓ) (huu' : u ≤ u')
    (hleft : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - ℓ : ℤ) : EInt))))))
    (hright : IsZero ((X.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((a + u - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hleft' : IsZero ((X.H (n + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - ℓ' : ℤ) : EInt))))))
    (hright' : IsZero ((X.H (n - 1)).obj
      (mk₁ (homOfLE (le_top : ((a + u' - 1 : ℤ) : EInt) ≤ ⊤))))) :
    IsIso (X.windowMap n a ℓ u ℓ' u' hℓ hu hℓ' hu' hℓ'ℓ huu') := by
  rw [← X.windowEndpointMapIso_hom n a ℓ u ℓ' u' hℓ hu hℓ' hu' hℓ'ℓ huu'
    hleft hright hleft' hright']
  infer_instance

end CategoryTheory.Abelian.SpectralObject
