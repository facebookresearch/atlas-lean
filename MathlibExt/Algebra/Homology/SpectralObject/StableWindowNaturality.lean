/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.StableWindowInterval
public import MathlibExt.Algebra.Homology.SpectralObject.RightEnlargementNaturality

/-!
# Naturality of the full stable-window comparison

A morphism of spectral objects commutes with the comparison from a
four-cut window to the full stable interval. The vanishing of the two
outside intervals earns the lower and upper endpoint isomorphisms.
Their maps are the native spectral-object endpoint maps.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I] [OrderBot I] [OrderTop I]
  {Y Z : SpectralObject C I}

/-- **Stable-window coefficient square.** Under zero lower and upper
outside intervals, a spectral-object morphism commutes with the native
comparison from \(E^{n}(l,i,j,u)\) to \(E^{n}(\bot,i,j,\top)\).
All four vanishing assumptions concern the original interval objects.

Source: derived here. -/
@[reassoc]
theorem stableWindowIntervalIso_naturality (φ : Y ⟶ Z) (n : ℤ)
    {l i j u : I} (hli : l ≤ i) (hij : i ≤ j) (hju : j ≤ u)
    (hLY : IsZero ((Y.H (n + 1)).obj (mk₁ (homOfLE (show (⊥ : I) ≤ l from bot_le)))))
    (hUY : IsZero ((Y.H (n - 1)).obj (mk₁ (homOfLE (show u ≤ (⊤ : I) from le_top)))))
    (hLZ : IsZero ((Z.H (n + 1)).obj (mk₁ (homOfLE (show (⊥ : I) ≤ l from bot_le)))))
    (hUZ : IsZero ((Z.H (n - 1)).obj (mk₁ (homOfLE (show u ≤ (⊤ : I) from le_top))))) :
    Hom.EMap φ (homOfLE hli) (homOfLE hij) (homOfLE hju)
        (n - 1) n (n + 1) (by omega) (by omega) ≫
        (Z.stableWindowIntervalIso n hli hij hju hLZ hUZ).hom =
      (Y.stableWindowIntervalIso n hli hij hju hLY hUY).hom ≫
        Hom.EMap φ (homOfLE (show (⊥ : I) ≤ i from bot_le)) (homOfLE hij)
          (homOfLE (show j ≤ (⊤ : I) from le_top))
          (n - 1) n (n + 1) (by omega) (by omega) := by
  let eLY := Y.isoMapFourδ₁Toδ₀' (⊥ : I) l i j u bot_le hli hij hju
    (n - 1) n (n + 1) hLY (by omega) (by omega)
  let eLZ := Z.isoMapFourδ₁Toδ₀' (⊥ : I) l i j u bot_le hli hij hju
    (n - 1) n (n + 1) hLZ (by omega) (by omega)
  let eUY := Y.isoMapFourδ₄Toδ₃' (⊥ : I) i j u (⊤ : I) bot_le hij hju le_top
    (n - 1) n (n + 1) hUY (by omega) (by omega)
  let eUZ := Z.isoMapFourδ₄Toδ₃' (⊥ : I) i j u (⊤ : I) bot_le hij hju le_top
    (n - 1) n (n + 1) hUZ (by omega) (by omega)
  let m := Hom.EMap φ (homOfLE hli) (homOfLE hij) (homOfLE hju)
    (n - 1) n (n + 1) (by omega) (by omega)
  let t := Hom.EMap φ (homOfLE (show (⊥ : I) ≤ i from bot_le)) (homOfLE hij)
    (homOfLE hju) (n - 1) n (n + 1) (by omega) (by omega)
  let b := Hom.EMap φ (homOfLE (show (⊥ : I) ≤ i from bot_le)) (homOfLE hij)
    (homOfLE (show j ≤ (⊤ : I) from le_top))
    (n - 1) n (n + 1) (by omega) (by omega)
  have hL : t ≫ eLZ.hom = eLY.hom ≫ m := by
    exact φ.rightHomologyInclusion_naturality (⊥ : I) l i j u
      bot_le hli hij hju (n - 1) n (n + 1) (by omega) (by omega)
  have hLi : m ≫ eLZ.inv = eLY.inv ≫ t := by
    have ht := congrArg (fun f => eLY.inv ≫ f ≫ eLZ.inv) hL
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using ht.symm
  have hU : t ≫ eUZ.hom = eUY.hom ≫ b := by
    exact (φ.rightEnlargement_naturality (⊥ : I) i j u (⊤ : I)
      bot_le hij hju le_top (n - 1) n (n + 1) (by omega) (by omega)).symm
  change m ≫ (eLZ.inv ≫ eUZ.hom) = (eLY.inv ≫ eUY.hom) ≫ b
  calc
    _ = (m ≫ eLZ.inv) ≫ eUZ.hom := by simp only [Category.assoc]
    _ = (eLY.inv ≫ t) ≫ eUZ.hom := by rw [hLi]
    _ = eLY.inv ≫ (t ≫ eUZ.hom) := by simp only [Category.assoc]
    _ = eLY.inv ≫ (eUY.hom ≫ b) := by rw [hU]
    _ = _ := by simp only [Category.assoc]

end CategoryTheory.Abelian.SpectralObject
