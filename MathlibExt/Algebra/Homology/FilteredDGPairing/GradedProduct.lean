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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.ImageQuotients

/-!
# Products on associated cohomology image quotients

The filtered DG product gives
`I_b(HⁿF) ⊗ I_d(HᵐG) ⟶ I_{b+d}(Hⁿ⁺ᵐH)`.
If `a+d ≤ s`, `b+c ≤ s` and `b+d ≤ t`, this map induces
`(I_b/I_a) ⊗ (I_d/I_c) ⟶ I_t/I_s`. The two relation equations
follow from the ordered image-product equations. Descent uses the
existing tensor-cokernel colimit.

The construction is natural in compatible original DG coefficient maps.
No multiplication on these quotient objects is an input.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]
  {F G H : EInt ⥤ CochainComplex C ℤ} (D : Filtered F G H)
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]

/-- The actual image product followed by its ordered inclusion into an upper output cut. -/
def cohomologyImageUpperProduct
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (b d t n m k : ℤ) (hupper : b + d ≤ t) (hnm : n + m = k) :
    cohomologyImage F n b ⊗ cohomologyImage G m d ⟶ cohomologyImage H k t :=
  D.cohomologyImageProduct hH b d n m k hnm ≫
    cohomologyImageStep H k (b + d) t hupper

/-- The upper-cut product is the original total cohomology product under inclusion. -/
@[reassoc]
theorem cohomologyImageUpperProduct_inclusion
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (b d t n m k : ℤ) (hupper : b + d ≤ t) (hnm : n + m = k) :
    D.cohomologyImageUpperProduct hH b d t n m k hupper hnm ≫
        Abelian.image.ι (cohomologyToTotal H k t) =
      (Abelian.image.ι (cohomologyToTotal F n b) ⊗ₘ
        Abelian.image.ι (cohomologyToTotal G m d)) ≫ D.total.homologyProductAt n m k hnm := by
  rw [cohomologyImageUpperProduct, Category.assoc,
    cohomologyImageStep_inclusion, cohomologyImageProduct_inclusion]

/-- An original left-cut relation factors through its smaller output image piece. -/
@[reassoc]
theorem cohomologyImageUpperProduct_leftStep
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (a b d t n m k : ℤ) (hab : a ≤ b) (hupper : b + d ≤ t) (hnm : n + m = k) :
    (cohomologyImageStep F n a b hab ⊗ₘ 𝟙 (cohomologyImage G m d)) ≫
        D.cohomologyImageUpperProduct hH b d t n m k hupper hnm =
      D.cohomologyImageProduct hH a d n m k hnm ≫
        cohomologyImageStep H k (a + d) t ((add_le_add_right hab d).trans hupper) := by
  have hp := D.cohomologyImageProduct_ordered hH a d b d n m k hab le_rfl hnm
  simp only [cohomologyImageStep_self] at hp
  rw [cohomologyImageUpperProduct, ← Category.assoc, hp, Category.assoc,
    cohomologyImageStep_comp]

/-- An original right-cut relation factors through its smaller output image piece. -/
@[reassoc]
theorem cohomologyImageUpperProduct_rightStep
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (b c d t n m k : ℤ) (hcd : c ≤ d) (hupper : b + d ≤ t) (hnm : n + m = k) :
    (𝟙 (cohomologyImage F n b) ⊗ₘ cohomologyImageStep G m c d hcd) ≫
        D.cohomologyImageUpperProduct hH b d t n m k hupper hnm =
      D.cohomologyImageProduct hH b c n m k hnm ≫
        cohomologyImageStep H k (b + c) t ((add_le_add_left hcd b).trans hupper) := by
  have hp := D.cohomologyImageProduct_ordered hH b c b d n m k le_rfl hcd hnm
  simp only [cohomologyImageStep_self] at hp
  rw [cohomologyImageUpperProduct, ← Category.assoc, hp, Category.assoc,
    cohomologyImageStep_comp]

/-- The left-cut relation becomes zero in the specified output image quotient. -/
theorem cohomologyImageUpperProduct_left_zero
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (a b d s t n m k : ℤ) (hab : a ≤ b) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hupper : b + d ≤ t) (hnm : n + m = k) :
    (cohomologyImageStep F n a b hab ⊗ₘ 𝟙 (cohomologyImage G m d)) ≫
        D.cohomologyImageUpperProduct hH b d t n m k hupper hnm ≫
          cokernel.π (cohomologyImageStep H k s t hst) = 0 := by
  rw [← Category.assoc, cohomologyImageUpperProduct_leftStep,
    ← cohomologyImageStep_comp H k (a + d) s t hleft hst]
  simp only [Category.assoc, cokernel.condition, comp_zero]

/-- The right-cut relation becomes zero in the specified output image quotient. -/
theorem cohomologyImageUpperProduct_right_zero
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (b c d s t n m k : ℤ) (hcd : c ≤ d) (hst : s ≤ t)
    (hright : b + c ≤ s) (hupper : b + d ≤ t) (hnm : n + m = k) :
    (𝟙 (cohomologyImage F n b) ⊗ₘ cohomologyImageStep G m c d hcd) ≫
        D.cohomologyImageUpperProduct hH b d t n m k hupper hnm ≫
          cokernel.π (cohomologyImageStep H k s t hst) = 0 := by
  rw [← Category.assoc, cohomologyImageUpperProduct_rightStep,
    ← cohomologyImageStep_comp H k (b + c) s t hright hst]
  simp only [Category.assoc, cokernel.condition, comp_zero]

/-- Product on the actual associated image quotients, obtained by tensor-cokernel descent. -/
def cohomologyImageGradedProduct
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (a b c d s t n m k : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t) (hnm : n + m = k) :
    cohomologyImageQuotient F n a b hab ⊗ cohomologyImageQuotient G m c d hcd ⟶
      cohomologyImageQuotient H k s t hst :=
  tensorCokernelDesc (cohomologyImageStep F n a b hab) (cohomologyImageStep G m c d hcd)
    (D.cohomologyImageUpperProduct hH b d t n m k hupper hnm ≫
      cokernel.π (cohomologyImageStep H k s t hst)) (by
        apply coprod.hom_ext
        · rw [coprod.inl_desc_assoc]
          simpa only [tensorHom_id, comp_zero] using
            D.cohomologyImageUpperProduct_left_zero hH a b d s t n m k hab hst hleft hupper hnm
        · rw [coprod.inr_desc_assoc]
          simpa only [id_tensorHom, comp_zero] using
            D.cohomologyImageUpperProduct_right_zero hH b c d s t n m k hcd hst hright hupper hnm)

/-- The quotient product reads out the original image product on representatives. -/
@[reassoc (attr := simp)]
theorem cohomologyImageGradedProduct_projection
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (a b c d s t n m k : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t) (hnm : n + m = k) :
    (cokernel.π (cohomologyImageStep F n a b hab) ⊗ₘ
        cokernel.π (cohomologyImageStep G m c d hcd)) ≫
        D.cohomologyImageGradedProduct hH a b c d s t n m k
          hab hcd hst hleft hright hupper hnm =
      D.cohomologyImageUpperProduct hH b d t n m k hupper hnm ≫
        cokernel.π (cohomologyImageStep H k s t hst) :=
  tensor_cokernel_π_comp_tensorCokernelDesc _ _ _ _

variable {F' G' H' : EInt ⥤ CochainComplex C ℤ} (D' : Filtered F' G' H')
  [HomologicalComplex.HasTensor (F'.obj ⊤) (G'.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F'.obj (a : EInt)) (G'.obj (b : EInt))]

variable {D D'}

/-- Original DG coefficient maps commute with the product into an upper output image cut. -/
@[reassoc]
theorem Compatible.cohomologyImageUpperProduct
    {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'} (hD : D.Compatible D' α β γ)
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (b d t n m k : ℤ) (hupper : b + d ≤ t) (hnm : n + m = k) :
    (cohomologyImageMap α n b ⊗ₘ cohomologyImageMap β m d) ≫
        D'.cohomologyImageUpperProduct hH' b d t n m k hupper hnm =
      D.cohomologyImageUpperProduct hH b d t n m k hupper hnm ≫ cohomologyImageMap γ k t := by
  rw [cohomologyImageUpperProduct, ← Category.assoc,
    hD.cohomologyImageProduct hH hH', Category.assoc,
    ← cohomologyImageMap_ordered γ k (b + d) t hupper]
  rfl

/-- Original DG coefficient maps commute with the constructed associated-graded product. -/
@[reassoc]
theorem Compatible.cohomologyImageGradedProduct
    {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'} (hD : D.Compatible D' α β γ)
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (a b c d s t n m k : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t) (hnm : n + m = k) :
    (cohomologyImageQuotientMap α n a b hab ⊗ₘ cohomologyImageQuotientMap β m c d hcd) ≫
        D'.cohomologyImageGradedProduct hH' a b c d s t n m k
          hab hcd hst hleft hright hupper hnm =
      D.cohomologyImageGradedProduct hH a b c d s t n m k
          hab hcd hst hleft hright hupper hnm ≫ cohomologyImageQuotientMap γ k s t hst := by
  letI := epi_tensor_cokernel_π (cohomologyImageStep F n a b hab)
    (cohomologyImageStep G m c d hcd)
  apply (cancel_epi (cokernel.π (cohomologyImageStep F n a b hab) ⊗ₘ
    cokernel.π (cohomologyImageStep G m c d hcd))).1
  calc
    _ = (cohomologyImageMap α n b ⊗ₘ cohomologyImageMap β m d) ≫
        (cokernel.π (cohomologyImageStep F' n a b hab) ⊗ₘ
          cokernel.π (cohomologyImageStep G' m c d hcd)) ≫
        D'.cohomologyImageGradedProduct hH' a b c d s t n m k
          hab hcd hst hleft hright hupper hnm := by
      rw [tensorHom_comp_tensorHom_assoc, cohomologyImageQuotientMap_projection,
        cohomologyImageQuotientMap_projection, ← tensorHom_comp_tensorHom_assoc]
    _ = D.cohomologyImageUpperProduct hH b d t n m k hupper hnm ≫
        cohomologyImageMap γ k t ≫ cokernel.π (cohomologyImageStep H' k s t hst) := by
      rw [cohomologyImageGradedProduct_projection, ← Category.assoc,
        hD.cohomologyImageUpperProduct hH hH', Category.assoc]
    _ = _ := by
      rw [← cohomologyImageQuotientMap_projection γ k s t hst,
        ← Category.assoc, ← cohomologyImageGradedProduct_projection]

end HomologicalComplex.DGCochainPairing.Filtered
