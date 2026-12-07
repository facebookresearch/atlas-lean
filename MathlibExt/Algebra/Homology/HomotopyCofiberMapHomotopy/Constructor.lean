/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.SourceData
public import MathlibExt.Algebra.Homology.Homotopy

/-!
# Homotopies between native cofiber maps for any shape

Maps from a native cofiber are homotopic when their target restrictions
have a specified chain homotopy and their shifted-source restrictions
differ by the signed boundary of specified two-step source data together
with the source arrow composed with that target homotopy. The resulting
homotopy uses the actual native cofiber terms and differential. No
predecessor, loop exclusion or boundary contraction is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.homotopyCofiber.MapHomotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G K : HomologicalComplex C c} (φ : F ⟶ G) [HasHomotopyCofiber φ]
  {f₁ f₂ : homotopyCofiber φ ⟶ K}
  (H : Homotopy (inr φ ≫ f₁) (inr φ ≫ f₂)) (γ : SecondSourceData F K)

private def components (i j : ι) : (homotopyCofiber φ).X i ⟶ K.X j :=
  if hji : c.Rel j i then
    if hi : c.Rel i (c.next i) then
      fstX φ i (c.next i) hi ≫ γ (c.next i) j ⟨i, hji, hi⟩ + sndX φ i ≫ H.hom i j
    else sndX φ i ≫ H.hom i j
  else 0

private theorem components_zero (i j : ι) (hji : ¬ c.Rel j i) :
    components φ H γ i j = 0 := by
  simp only [components, dif_neg hji]

private theorem inrX_components (i j : ι) :
    inrX φ i ≫ components φ H γ i j = H.hom i j := by
  by_cases hji : c.Rel j i
  · by_cases hi : c.Rel i (c.next i)
    · simp [components, hji, hi, Category.assoc, Preadditive.comp_add]
    · simp [components, hji, hi, Category.assoc]
  · rw [components_zero φ H γ i j hji, comp_zero, H.zero i j hji]

private theorem inlX_components (k i j : ι) (hik : c.Rel i k) (hji : c.Rel j i) :
    inlX φ k i hik ≫ components φ H γ i j = γ k j ⟨i, hji, hik⟩ := by
  obtain rfl := c.next_eq' hik
  simp [components, hji, hik, Category.assoc, Preadditive.comp_add]

private theorem inlX_dNext (k j : ι) (hjk : c.Rel j k) :
    inlX φ k j hjk ≫ HomologicalComplex.dNext j (components φ H γ) =
      -outgoing γ k j hjk + φ.f k ≫ H.hom k j := by
  rw [HomologicalComplex.dNext_eq _ hjk]
  by_cases hk : c.Rel k (c.next k)
  · rw [← Category.assoc, inlX_d φ j k (c.next k) hjk hk,
      Preadditive.add_comp]
    simp [outgoing, hk, Category.assoc, inlX_components,
      inrX_components, Preadditive.neg_comp]
  · rw [← Category.assoc, inlX_d' φ j k hjk hk]
    simp [outgoing, hk, Category.assoc, inrX_components]

private theorem inlX_prevD (k j : ι) (hjk : c.Rel j k) :
    inlX φ k j hjk ≫ HomologicalComplex.prevD j (components φ H γ) =
      incoming γ k j hjk := by
  by_cases hp : c.Rel (c.prev j) j
  · rw [HomologicalComplex.prevD_eq _ hp, ← Category.assoc,
      inlX_components φ H γ k j (c.prev j) hjk hp]
    simp only [incoming, dif_pos hp]
  · rw [HomologicalComplex.prevD_eq_zero _ j hp, comp_zero]
    simp only [incoming, dif_neg hp]

private theorem inrX_nullHomotopicMap (j : ι) :
    inrX φ j ≫ (Homotopy.nullHomotopicMap (components φ H γ)).f j =
      inrX φ j ≫ (f₁ - f₂).f j := by
  have hfamily : (fun i j => (inr φ).f i ≫ components φ H γ i j) = H.hom := by
    funext i j
    exact inrX_components φ H γ i j
  change inrX φ j ≫
    (HomologicalComplex.dNext j (components φ H γ) +
      HomologicalComplex.prevD j (components φ H γ)) =
    inrX φ j ≫ (f₁.f j - f₂.f j)
  rw [Preadditive.comp_add,
    ← HomologicalComplex.dNext_comp_left (inr φ) (components φ H γ) j,
    ← HomologicalComplex.prevD_comp_left (inr φ) (components φ H γ) j,
    hfamily, Preadditive.comp_sub]
  have hh := H.comm j
  simp only [HomologicalComplex.comp_f] at hh
  rw [hh]
  abel

variable (hsource : ∀ i j (hji : c.Rel j i),
  inlX φ i j hji ≫ f₁.f j = boundary γ i j hji + φ.f i ≫ H.hom i j +
    inlX φ i j hji ≫ f₂.f j)

private theorem nullHomotopicMap_eq_sub :
    Homotopy.nullHomotopicMap (components φ H γ) = f₁ - f₂ := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · change inlX φ (c.next j) j hj ≫
        (HomologicalComplex.dNext j (components φ H γ) +
          HomologicalComplex.prevD j (components φ H γ)) =
        inlX φ (c.next j) j hj ≫ (f₁.f j - f₂.f j)
      rw [Preadditive.comp_add, inlX_dNext, inlX_prevD, Preadditive.comp_sub,
        hsource (c.next j) j hj]
      simp only [boundary]
      abel
    · exact inrX_nullHomotopicMap φ H γ j
  · exact ext_from_X' φ j hj (inrX_nullHomotopicMap φ H γ j)

/-- Construct an actual homotopy of native cofiber maps from target
homotopy data and the signed related two-step source condition. -/
def descHomotopyAnyShape : Homotopy f₁ f₂ :=
  Homotopy.ofNullHomotopicMapEqSub (components φ H γ)
    (components_zero φ H γ) (nullHomotopicMap_eq_sub φ H γ hsource)

/-- The constructed homotopy recovers exactly the supplied target-map homotopy. -/
@[reassoc (attr := simp)]
theorem inrX_descHomotopyAnyShape_hom (i j : ι) :
    inrX φ i ≫ (descHomotopyAnyShape φ H γ hsource).hom i j = H.hom i j := by
  change inrX φ i ≫ components φ H γ i j = H.hom i j
  exact inrX_components φ H γ i j

/-- Its shifted-source component is the supplied second source data on
exactly the two related steps represented by the native cofiber. -/
@[reassoc (attr := simp)]
theorem inlX_descHomotopyAnyShape_hom (k i j : ι)
    (hik : c.Rel i k) (hji : c.Rel j i) :
    inlX φ k i hik ≫ (descHomotopyAnyShape φ H γ hsource).hom i j =
      γ k j ⟨i, hji, hik⟩ := by
  change inlX φ k i hik ≫ components φ H γ i j = γ k j ⟨i, hji, hik⟩
  exact inlX_components φ H γ k i j hik hji

end HomologicalComplex.homotopyCofiber.MapHomotopy
