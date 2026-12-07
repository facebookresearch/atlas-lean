/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.Constructor
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Comparison with the native integer map-homotopy constructor

On the integer cochain shape, related two-step source data are degree-minus-two
cochains. Their signed boundary is the native Hom-complex differential.
The arbitrary-shape cofiber-map homotopy therefore specializes to the
canonical native `mappingCone.descHomotopy` on the same actual data.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace HomologicalComplex.homotopyCofiber.MapHomotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {F G K : CochainComplex C ℤ}

/-- The integer cochain associated to the actual related two-step source data. -/
def secondSourceCochain (γ : SecondSourceData F K) : Cochain F K (-2) :=
  Cochain.mk (fun i j hij => γ i j ⟨i - 1, by
    change j + 1 = i - 1
    omega, by
    change i - 1 + 1 = i
    omega⟩)

theorem secondSourceCochain_delta_v (γ : SecondSourceData F K)
    (i j : ℤ) (hji : (ComplexShape.up ℤ).Rel j i) :
    (CochainComplex.HomComplex.δ (-2) (-1) (secondSourceCochain γ)).v i j (by
      change j + 1 = i at hji
      omega) = boundary γ i j hji := by
  rw [CochainComplex.HomComplex.δ_v (-2) (-1) (by decide) (secondSourceCochain γ)
    i j (by change j + 1 = i at hji; omega) (j - 1) (i + 1) rfl rfl]
  simp [secondSourceCochain, boundary, incoming, outgoing,
    show (-1 : ℤ).negOnePow = (-1 : ℤˣ) by decide, sub_eq_add_neg]

variable (φ : F ⟶ G) {f₁ f₂ : homotopyCofiber φ ⟶ K}
  (H : Homotopy (inr φ ≫ f₁) (inr φ ≫ f₂)) (γ : SecondSourceData F K)
  (hsource : ∀ i j (hji : (ComplexShape.up ℤ).Rel j i),
    inlX φ i j hji ≫ f₁.f j = boundary γ i j hji + φ.f i ≫ H.hom i j +
      inlX φ i j hji ≫ f₂.f j)

private theorem integer_source_equation :
    (CochainComplex.mappingCone.inl φ).comp (Cochain.ofHom f₁) (add_zero (-1)) =
      CochainComplex.HomComplex.δ (-2) (-1) (secondSourceCochain γ) +
        (Cochain.ofHom φ).comp (Cochain.ofHomotopy H) (zero_add (-1)) +
          (CochainComplex.mappingCone.inl φ).comp (Cochain.ofHom f₂) (add_zero (-1)) := by
  ext i j hij
  have hji : (ComplexShape.up ℤ).Rel j i := by
    change j + 1 = i
    omega
  simpa only [Cochain.add_v,
    Cochain.comp_v _ _ (add_zero (-1 : ℤ)) i j j hij (add_zero j),
    Cochain.comp_v _ _ (zero_add (-1 : ℤ)) i i j (add_zero i) hij,
    Cochain.ofHom_v, Cochain.ofHomotopy, Cochain.mk_v,
    secondSourceCochain_delta_v γ i j hji, CochainComplex.mappingCone.inl] using
    hsource i j hji

/-- The established native map-homotopy constructor on the same integer source data. -/
def integerDescHomotopy : Homotopy f₁ f₂ :=
  CochainComplex.mappingCone.descHomotopy φ f₁ f₂ (secondSourceCochain γ)
    (Cochain.ofHomotopy H) (integer_source_equation φ H γ hsource)
      (Cochain.equivHomotopy _ _ H).2

/-- The arbitrary-shape constructor recovers the native integer constructor,
with the same related components and sign convention. -/
theorem descHomotopyAnyShape_up_eq_integerDescHomotopy :
    descHomotopyAnyShape φ H γ hsource = integerDescHomotopy φ H γ hsource := by
  ext i j
  by_cases hji : (ComplexShape.up ℤ).Rel j i
  · have hij : i + (-1) = j := by
      change j + 1 = i at hji
      omega
    apply ext_from_X φ (i + 1) i rfl
    · rw [inlX_descHomotopyAnyShape_hom φ H γ hsource (i + 1) i j rfl hji]
      change γ (i + 1) j ⟨i, hji, rfl⟩ =
        (CochainComplex.mappingCone.inl φ).v (i + 1) i (by simp) ≫
          (integerDescHomotopy φ H γ hsource).hom i j
      simp [integerDescHomotopy, CochainComplex.mappingCone.descHomotopy,
        Cochain.equivHomotopy, hij, secondSourceCochain,
        CochainComplex.mappingCone.inl_v_descCochain_v]
    · rw [inrX_descHomotopyAnyShape_hom φ H γ hsource i j]
      change H.hom i j = (CochainComplex.mappingCone.inr φ).f i ≫
        (integerDescHomotopy φ H γ hsource).hom i j
      simp [integerDescHomotopy, CochainComplex.mappingCone.descHomotopy,
        Cochain.equivHomotopy, hij, Cochain.ofHomotopy,
        CochainComplex.mappingCone.inr_f_descCochain_v]
  · simp only [Homotopy.zero _ _ _ hji]

end HomologicalComplex.homotopyCofiber.MapHomotopy
