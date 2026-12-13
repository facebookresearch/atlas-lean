/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductTail
public import MathlibExt.CategoryTheory.Preadditive.CountableProductBand
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Computed finite-band complexes in original product coordinates

For a complex with finite earlier-row differential formulas, the factors
M ≤ n < N form a finite complex. Its differential is the original matrix
restricted to this band, with all earlier coordinates set to zero. The
original tail at cutoff M projects onto this complex degreewise.

No diagonal entry is assumed invertible. Only the given products and finite
products are used; there is no upper support bound on the original complex.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe uC vC uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I}
  (K : HomologicalComplex C c) (X : I → ℕ → C)
  [∀ i, HasProduct (X i)] (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
  (b : ∀ i j n, X i n ⟶ X j n)
  (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
  (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
    (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
      ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))
  (M N : ℕ)

/-- Project an original degree object to its finite band in the given product chart. -/
def countableProductBandProjectionComponent (i : I) :
    K.X i ⟶ ∏ᶜ (fun n : Pi.finiteBandIndex M N => X i n.1.val) :=
  (χ i).hom ≫ Pi.finiteBandProjection M N (X i)

/-- Zero-extend an original finite band in a specified degree product chart. -/
def countableProductBandSectionComponent (i : I) :
    (∏ᶜ (fun n : Pi.finiteBandIndex M N => X i n.1.val)) ⟶ K.X i :=
  Pi.finiteBandSection M N (X i) ≫ (χ i).inv

local notation "p" i => countableProductBandProjectionComponent K X χ M N i
local notation "s" i => countableProductBandSectionComponent K X χ M N i
local notation "q" L i =>
  (countableProductPrefixProjection K X χ b a hrow L).f i

/-- The band projection retains the original product coordinate at every band index. -/
@[reassoc (attr := simp)]
theorem countableProductBandProjectionComponent_π
    (i : I) (n : Pi.finiteBandIndex M N) :
    p i ≫ Pi.π _ n = (χ i).hom ≫ Pi.π (X i) n.1.val := by
  simp only [countableProductBandProjectionComponent, Category.assoc,
    Pi.finiteBandProjection_π]

/-- The degreewise zero extension is a section of the original band projection. -/
@[reassoc (attr := simp)]
theorem countableProductBandSection_projection (i : I) :
    s i ≫ p i = 𝟙 _ := by
  simp only [countableProductBandSectionComponent,
    countableProductBandProjectionComponent, Category.assoc, Iso.inv_hom_id_assoc]
  exact Pi.finiteBandSection_projection M N (X i)

/-- The zero extension has zero smaller prefix in the original complex coordinates. -/
@[reassoc (attr := simp)]
theorem countableProductBandSection_prefix (i : I) :
    s i ≫ q M i = 0 := by
  simp only [countableProductBandSectionComponent, countableProductPrefixProjection_f,
    Category.assoc, Iso.inv_hom_id_assoc]
  exact Pi.finiteBandSection_prefix M N (X i)

/-- The original band projection factors through the original larger prefix. -/
@[reassoc (attr := simp)]
theorem countableProductPrefixProjection_band (i : I) :
    q N i ≫ Pi.finitePrefixBandRestriction M N (X i) = p i := by
  simp only [countableProductPrefixProjection_f, countableProductBandProjectionComponent,
    Category.assoc, Pi.finitePrefixProjection_band]

/-- Two original maps with the same smaller prefix and band have the same larger prefix. -/
theorem countableProductPrefixProjection_eq_of_band (i : I) {Z : C}
    (f g : Z ⟶ K.X i) (hM : f ≫ q M i = g ≫ q M i)
    (hB : f ≫ p i = g ≫ p i) : f ≫ q N i = g ≫ q N i := by
  simpa only [countableProductPrefixProjection_f,
    countableProductBandProjectionComponent, Category.assoc] using
      Pi.finitePrefixProjection_eq_of_band M N (X i)
        (f ≫ (χ i).hom) (g ≫ (χ i).hom)
        (by simpa only [countableProductPrefixProjection_f, Category.assoc] using hM)
        (by simpa only [countableProductBandProjectionComponent, Category.assoc] using hB)

/-- Zero smaller prefix and zero band imply zero larger prefix of the original map. -/
theorem countableProductPrefixProjection_zero_of_band (i : I) {Z : C}
    (f : Z ⟶ K.X i) (hM : f ≫ q M i = 0) (hB : f ≫ p i = 0) :
    f ≫ q N i = 0 := by
  simpa only [zero_comp] using
    countableProductPrefixProjection_eq_of_band K X χ b a hrow M N i f 0
      (by simpa only [zero_comp] using hM) (by simpa only [zero_comp] using hB)

/-- The original differential carries a zero smaller prefix to a zero smaller prefix. -/
theorem countableProductDifferential_zero_prefix (i j : I) {Z : C}
    (f : Z ⟶ K.X i) (hM : f ≫ q M i = 0) :
    f ≫ K.d i j ≫ q M j = 0 := by
  calc
    _ = (f ≫ q M i) ≫ (countableProductPrefix K X χ b a hrow M).d i j := by
      simpa only [Category.assoc] using
        (congrArg (fun t => f ≫ t)
          ((countableProductPrefixProjection K X χ b a hrow M).comm i j)).symm
    _ = 0 := by rw [hM, zero_comp]

/-- On the original smaller tail, the band determines the band of the differential. -/
theorem countableProductBandDifferential_determined (i j : I) {Z : C}
    (f g : Z ⟶ K.X i) (hf : f ≫ q M i = 0) (hg : g ≫ q M i = 0)
    (hB : f ≫ p i = g ≫ p i) :
    f ≫ K.d i j ≫ p j = g ≫ K.d i j ≫ p j := by
  have hN := countableProductPrefixProjection_eq_of_band K X χ b a hrow M N i f g
    (hf.trans hg.symm) hB
  have hd := productPrefixDifferential_determined K X χ b a hrow N i j f g hN
  have h := congrArg (fun t => t ≫ Pi.finitePrefixBandRestriction M N (X j)) hd
  simpa only [Category.assoc, countableProductPrefixProjection_band] using h

/-- The computed band complex uses the original differential between zero extension
and the original finite-band projection. -/
def countableProductBand : HomologicalComplex C c where
  X i := ∏ᶜ (fun n : Pi.finiteBandIndex M N => X i n.1.val)
  d i j := s i ≫ K.d i j ≫ p j
  shape i j hij := by simp only [K.shape i j hij, zero_comp, comp_zero]
  d_comp_d' i j k _ _ := by
    have hf : (s i ≫ K.d i j) ≫ q M j = 0 :=
      countableProductDifferential_zero_prefix K X χ b a hrow M i j (s i)
        (countableProductBandSection_prefix K X χ b a hrow M N i)
    have hg : ((s i ≫ K.d i j) ≫ p j ≫ s j) ≫ q M j = 0 := by
      simp only [Category.assoc, countableProductBandSection_prefix, comp_zero]
    have hp : ((s i ≫ K.d i j) ≫ p j ≫ s j) ≫ p j =
        (s i ≫ K.d i j) ≫ p j := by
      simp only [Category.assoc, countableProductBandSection_projection, Category.comp_id]
    have hd := countableProductBandDifferential_determined K X χ b a hrow M N j k
      ((s i ≫ K.d i j) ≫ p j ≫ s j) (s i ≫ K.d i j) hg hf hp
    calc
      _ = (s i ≫ K.d i j) ≫ K.d j k ≫ p k := by
        simpa only [Category.assoc] using hd
      _ = 0 := by rw [Category.assoc, K.d_comp_d_assoc, comp_zero]

/-- Every differential row is the original finite earlier-row matrix restricted to
the band. The diagonal entries are arbitrary morphisms. -/
theorem countableProductBand_d_π (i j : I) (n : Pi.finiteBandIndex M N) :
    (countableProductBand K X χ b a hrow M N).d i j ≫ Pi.π _ n =
      Pi.π (fun k : Pi.finiteBandIndex M N => X i k.1.val) n ≫ b i j n.1.val +
        ∑ k : Fin n.1.val,
          if hm : M ≤ k.val then
            Pi.π (fun l : Pi.finiteBandIndex M N => X i l.1.val)
              ⟨⟨k.val, lt_trans k.isLt n.1.isLt⟩, hm⟩ ≫ a i j n.1.val k else 0 := by
  simp only [countableProductBand, countableProductBandProjectionComponent,
    countableProductBandSectionComponent, Category.assoc, Pi.finiteBandProjection_π,
    hrow, Iso.inv_hom_id_assoc, Preadditive.comp_add, Preadditive.comp_sum]
  rw [Pi.finiteBandSection_π_assoc,
    dif_pos (show M ≤ n.1.val ∧ n.1.val < N from ⟨n.2, n.1.isLt⟩)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hm : M ≤ k.val
  · rw [Pi.finiteBandSection_π_assoc,
      dif_pos (show M ≤ k.val ∧ k.val < N from ⟨hm, lt_trans k.isLt n.1.isLt⟩),
      dif_pos hm]
  · have hn : ¬ (M ≤ k.val ∧ k.val < N) := fun h => hm h.1
    rw [Pi.finiteBandSection_π_assoc, dif_neg hn, zero_comp, dif_neg hm]

local notation "pM" => countableProductPrefixProjection K X χ b a hrow M
local notation "ιM" => kernel.ι pM

/-- The original tail at cutoff M projects to the computed finite-band complex. -/
def countableProductBandProjection :
    kernel pM ⟶ countableProductBand K X χ b a hrow M N where
  f i := ιM.f i ≫ p i
  comm' i j _ := by
    have hf : ιM.f i ≫ q M i = 0 := by
      simpa only [comp_f, zero_f] using
        congrArg (fun t => t.f i) (kernel.condition pM)
    have hg : ((ιM.f i ≫ p i) ≫ s i) ≫ q M i = 0 := by
      simp only [Category.assoc, countableProductBandSection_prefix, comp_zero]
    have hp : ((ιM.f i ≫ p i) ≫ s i) ≫ p i = ιM.f i ≫ p i := by
      simp only [Category.assoc, countableProductBandSection_projection, Category.comp_id]
    have hd := countableProductBandDifferential_determined K X χ b a hrow M N i j
      ((ιM.f i ≫ p i) ≫ s i) (ιM.f i) hg hf hp
    calc
      _ = ιM.f i ≫ K.d i j ≫ p j := by
        simpa only [countableProductBand, Category.assoc] using hd
      _ = _ := ιM.comm_assoc i j (p j)

/-- The degree component is the original tail inclusion followed by band projection. -/
@[simp]
theorem countableProductBandProjection_f (i : I) :
    (countableProductBandProjection K X χ b a hrow M N).f i =
      ιM.f i ≫ countableProductBandProjectionComponent K X χ M N i := rfl

/-- Every degree component is epic, using zero extension into the actual tail kernel. -/
instance countableProductBandProjection_f_epi (i : I) :
    Epi ((countableProductBandProjection K X χ b a hrow M N).f i) := by
  let e := PreservesKernel.iso (eval C c i) pM
  let l := kernel.lift (pM.f i) (s i)
    (countableProductBandSection_prefix K X χ b a hrow M N i)
  have hl : (l ≫ e.inv) ≫ ιM.f i = s i := by
    rw [Category.assoc]
    change l ≫ e.inv ≫ (eval C c i).map ιM = s i
    rw [PreservesKernel.iso_inv_ι, kernel.lift_ι]
  have h : (l ≫ e.inv) ≫
      (countableProductBandProjection K X χ b a hrow M N).f i = 𝟙 _ := by
    rw [countableProductBandProjection_f, ← Category.assoc, hl,
      countableProductBandSection_projection]
  exact epi_of_epi_fac h

/-- The original tail-at-M band projection is epic as a morphism of complexes. -/
instance countableProductBandProjection_epi :
    Epi (countableProductBandProjection K X χ b a hrow M N) :=
  epi_of_epi_f _ (fun i => countableProductBandProjection_f_epi K X χ b a hrow M N i)

end HomologicalComplex

