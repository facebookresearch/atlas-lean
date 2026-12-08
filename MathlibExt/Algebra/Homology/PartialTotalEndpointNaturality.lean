/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalEndpointHomologyNaturality
public import MathlibExt.Algebra.Homology.PartialTotalFirstPageNaturality
public import MathlibExt.Algebra.Homology.PartialTotalEndpointVanishing

/-!
# Naturality of partial-total endpoints and stable image quotients

The original map of completed filtrations gives the map on endpoint
homology. Mapping-cone homology and its zero-source comparison identify it
with the homology of the same full-total map.

The degreewise vanishing of the omitted intervals also preserves the
native page maps. Endpoint stabilization therefore identifies every stable
page map with the map of the two successive images in total homology.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {B B' : HomologicalComplex₂ C (.down ℕ) (.down ℕ)}

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

private lemma omitted_left_isZero
    (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ)) (r : ℤ) (p q : ℕ)
    (hleft : (p : ℤ) < r) :
    IsZero ((B.partialTotalSpectralObject.H (-(p : ℤ) - (q : ℤ) + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((p : ℤ) - r : EInt))))) :=
  B.isZero_partialTotalSpectralObjectHObj_bot_to_neg
    (-(p : ℤ) - (q : ℤ) + 1) ((p : ℤ) - r) (by omega)

private lemma omitted_right_isZero
    (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ)) (r : ℤ) (hr : 1 ≤ r) (p q : ℕ)
    (hright : (q : ℤ) + 2 ≤ r) :
    IsZero ((B.partialTotalSpectralObject.H (-(p : ℤ) - (q : ℤ) - 1)).obj
      (mk₁ (homOfLE (le_top : ((p : ℤ) + r - 1 : EInt) ≤ ⊤)))) := by
  let s := ((p : ℤ) + r - 1).toNat
  have hs : (s : ℤ) = (p : ℤ) + r - 1 := Int.toNat_of_nonneg (by omega)
  have hb : p + q + 1 ≤ s := by omega
  have hd : -((p + q + 1 : ℕ) : ℤ) = -(p : ℤ) - (q : ℤ) - 1 := by
    push_cast
    omega
  have hi : ((s : ℤ) : EInt) = ((p : ℤ) + r - 1 : EInt) :=
    congrArg (fun z : ℤ => (z : EInt)) hs
  simpa only [hd, hi] using
    B.isZero_partialTotalSpectralObjectHObj_toTop_of_le s (p + q + 1) hb

/-- A stable native page map is the map of the same successive endpoint images. -/
@[reassoc]
lemma partialTotalStablePageImageCokernelIso_naturality (φ : B ⟶ B')
    (r : ℤ) (hr : 1 ≤ r) (p q : ℕ)
    (hleft : (p : ℤ) < r) (hright : (q : ℤ) + 2 ≤ r) :
    ((partialTotalSpectralSequenceMap φ).hom r hr).f (p, q) ≫
        (B'.partialTotalStablePageImageCokernelIso r hr p q hleft hright).hom =
      (B.partialTotalStablePageImageCokernelIso r hr p q hleft hright).hom ≫
        (partialTotalSpectralObjectMap φ).stableIntervalGradedMap
          (-(p : ℤ) - (q : ℤ)) ((core).le₁₂ (p, q)) := by
  let Φ := partialTotalSpectralObjectMap φ
  let n := -(p : ℤ) - (q : ℤ)
  let i₀ : EInt := ((p : ℤ) - r : ℤ)
  let i₁ : EInt := ((p : ℤ) - 1 : ℤ)
  let i₂ : EInt := (p : ℤ)
  let i₃ : EInt := ((p : ℤ) + r - 1 : ℤ)
  let eX := B.partialTotalSpectralObject.spectralSequencePageXIso core r hr (p, q)
    i₀ i₁ i₂ i₃ rfl rfl rfl rfl (n - 1) n (n + 1) rfl (by omega) (by omega)
  let eY := B'.partialTotalSpectralObject.spectralSequencePageXIso core r hr (p, q)
    i₀ i₁ i₂ i₃ rfl rfl rfl rfl (n - 1) n (n + 1) rfl (by omega) (by omega)
  let hLX := omitted_left_isZero B r p q hleft
  let hLY := omitted_left_isZero B' r p q hleft
  let hRX := omitted_right_isZero B r hr p q hright
  let hRY := omitted_right_isZero B' r hr p q hright
  let cX := B.partialTotalSpectralObject.finiteIntervalImageCokernelIso n
    ((core).le₀₁ r (p, q) hr) ((core).le₁₂ (p, q)) ((core).le₂₃ r (p, q) hr) hLX hRX
  let cY := B'.partialTotalSpectralObject.finiteIntervalImageCokernelIso n
    ((core).le₀₁ r (p, q) hr) ((core).le₁₂ (p, q)) ((core).le₂₃ r (p, q) hr) hLY hRY
  let m := Φ.EMap (homOfLE ((core).le₀₁ r (p, q) hr))
    (homOfLE ((core).le₁₂ (p, q))) (homOfLE ((core).le₂₃ r (p, q) hr))
    (n - 1) n (n + 1) (by omega) (by omega)
  have h₁ := Φ.pageMapComponent_pageXIso_hom core r hr (p, q)
    i₀ i₁ i₂ i₃ rfl rfl rfl rfl (n - 1) n (n + 1) rfl (by omega) (by omega)
  have h₂ := Φ.finiteIntervalImageCokernelIso_naturality n
    ((core).le₀₁ r (p, q) hr) ((core).le₁₂ (p, q)) ((core).le₂₃ r (p, q) hr)
    hLX hRX hLY hRY
  have s₁ : CommSq eX.hom (((partialTotalSpectralSequenceMap φ).hom r hr).f (p, q))
      m eY.hom := ⟨h₁.symm⟩
  have s₂ : CommSq cX.hom m (Φ.stableIntervalGradedMap n ((core).le₁₂ (p, q))) cY.hom :=
    ⟨h₂.symm⟩
  simpa only [partialTotalStablePageImageCokernelIso, Iso.trans_hom, Category.assoc] using
    (s₁.horiz_comp s₂).w.symm

end HomologicalComplex₂
