/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductPrefixCoherence
public import MathlibExt.Algebra.Homology.CountableProductPrefixCoefficients

/-!
# Depth and family naturality of the original prefix diagrams

The actual family coefficient maps commute with depth restriction on the
computed prefixes, native tails and coimage quotients. Original projections
and kernel inclusions prove these squares; none is an input hypothesis.

The earned quotient charts identify the same natural depth transformations.
An original product tuple, inserted before any quotient projection, has the
same readout as its actual family map followed by the smaller prefix.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uI uJ vJ

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I} {J : Type uJ} [Category.{vJ} J]
  (K : J ⥤ HomologicalComplex C c) (X : J ⥤ (I → ℕ → C))
  [∀ j i, HasProduct (X.obj j i)]
  (χ : ∀ j i, (K.obj j).X i ≅ ∏ᶜ X.obj j i)
  (b : ∀ j i l n, X.obj j i n ⟶ X.obj j l n)
  (a : ∀ j i l n, (k : Fin n) → X.obj j i k.val ⟶ X.obj j l n)
  (hrow : ∀ j i l n, (K.obj j).d i l ≫ (χ j l).hom ≫ Pi.π (X.obj j l) n =
    (χ j i).hom ≫ (Pi.π (X.obj j i) n ≫ b j i l n +
      ∑ k : Fin n, Pi.π (X.obj j i) k.val ≫ a j i l n k))
  (hcoeff : ∀ {j k} (f : j ⟶ k) i n,
    (K.map f).f i ≫ (χ k i).hom ≫ Pi.π (X.obj k i) n =
      (χ j i).hom ≫ Pi.π (X.obj j i) n ≫ X.map f i n)

local instance prefixProducts (N : ℕ) : ∀ j i, HasProduct (fun n : Fin N => X.obj j i n.val) :=
  fun _ _ => by infer_instance

local notation "PF" N => countableProductPrefixCoefficientFunctor K X χ b a hrow hcoeff N
local notation "πP" N => countableProductPrefixCoefficientProjection K X χ b a hrow hcoeff N
local notation "TF" N => countableProductTailCoefficientFunctor K X χ b a hrow hcoeff N
local notation "ιT" N => countableProductTailCoefficientInclusion K X χ b a hrow hcoeff N
local notation "CF" N => countableProductCoimageCoefficientFunctor K X χ b a hrow hcoeff N
local notation "πC" N => countableProductCoimageCoefficientProjection K X χ b a hrow hcoeff N
local notation "Q" N => countableProductCoimageCoefficientIso K X χ b a hrow hcoeff N
local notation "p" N j => countableProductPrefixProjection
  (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) N
local notation "ρ" M N h j => countableProductPrefixRestriction
  (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) M N h
local notation "t" M N h j => countableProductTailMap
  (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) M N h
local notation "Qρ" M N h j => countableProductPrefixQuotientRestriction
  (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) M N h

/-- Actual family prefix maps commute with restriction to the smaller depth. -/
@[reassoc]
theorem countableProductPrefix_depth_family (M N : ℕ) (hMN : M ≤ N)
    {j k : J} (f : j ⟶ k) :
    (PF N).map f ≫ ρ M N hMN k = ρ M N hMN j ≫ (PF M).map f := by
  apply (cancel_epi (p N j)).mp
  calc
    _ = K.map f ≫ p M k := by
      rw [← Category.assoc, ← (πP N).naturality f, Category.assoc,
        countableProductPrefixProjection_restriction]
    _ = _ := by
      rw [← Category.assoc, countableProductPrefixProjection_restriction]
      exact (πP M).naturality f

/-- Native tail family maps commute with the same depth maps, through the original inclusion. -/
@[reassoc]
theorem countableProductTail_depth_family (M N : ℕ) (hMN : M ≤ N)
    {j k : J} (f : j ⟶ k) :
    (TF N).map f ≫ t M N hMN k = t M N hMN j ≫ (TF M).map f := by
  apply (cancel_mono (kernel.ι (p M k))).mp
  simp only [Category.assoc, countableProductTailMap_ι,
    countableProductTailMap_ι_assoc, countableProductTailCoefficientFunctor_map_ι]

/-- Native coimage family maps commute with depth before using any quotient chart. -/
@[reassoc]
theorem countableProductCoimage_depth_family (M N : ℕ) (hMN : M ≤ N)
    {j k : J} (f : j ⟶ k) :
    (CF N).map f ≫ Qρ M N hMN k = Qρ M N hMN j ≫ (CF M).map f := by
  apply (cancel_epi (cokernel.π (kernel.ι (p N j)))).mp
  simp only [Category.assoc, countableProductCoimageCoefficientFunctor_map_π,
    countableProductCoimageCoefficientFunctor_map_π_assoc,
    countableProductPrefixQuotientRestriction_π,
    countableProductPrefixQuotientRestriction_π_assoc]

/-- Depth restriction is natural in the actual family of computed prefix complexes. -/
def countableProductPrefixDepthNatTrans (M N : ℕ) (hMN : M ≤ N) : PF N ⟶ PF M where
  app j := ρ M N hMN j
  naturality f := countableProductPrefix_depth_family K X χ b a hrow hcoeff M N hMN f

/-- The original tail depth maps form a natural transformation of coefficient families. -/
def countableProductTailDepthNatTrans (M N : ℕ) (hMN : M ≤ N) : TF N ⟶ TF M where
  app j := t M N hMN j
  naturality f := countableProductTail_depth_family K X χ b a hrow hcoeff M N hMN f

/-- The native coimage depth maps form a natural transformation of coefficient families. -/
def countableProductCoimageDepthNatTrans (M N : ℕ) (hMN : M ≤ N) : CF N ⟶ CF M where
  app j := Qρ M N hMN j
  naturality f := countableProductCoimage_depth_family K X χ b a hrow hcoeff M N hMN f

local notation "Pρ" M N h => countableProductPrefixDepthNatTrans K X χ b a hrow hcoeff M N h
local notation "Tρ" M N h => countableProductTailDepthNatTrans K X χ b a hrow hcoeff M N h
local notation "Cρ" M N h => countableProductCoimageDepthNatTrans K X χ b a hrow hcoeff M N h

/-- The original family prefix projections give the same smaller projection after depth change. -/
theorem countableProductPrefixDepthNatTrans_projection (M N : ℕ) (hMN : M ≤ N) :
    πP N ≫ Pρ M N hMN = πP M := by
  apply NatTrans.ext
  funext j
  exact countableProductPrefixProjection_restriction
    (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) M N hMN

/-- The natural tail depth map retains the original kernel inclusion in every family object. -/
theorem countableProductTailDepthNatTrans_inclusion (M N : ℕ) (hMN : M ≤ N) :
    Tρ M N hMN ≫ ιT M = ιT N := by
  apply NatTrans.ext
  funext j
  exact countableProductTailMap_ι
    (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) M N hMN

/-- Original quotient projections commute with depth before the computed chart is applied. -/
theorem countableProductCoimageDepthNatTrans_projection (M N : ℕ) (hMN : M ≤ N) :
    πC N ≫ Cρ M N hMN = πC M := by
  apply NatTrans.ext
  funext j
  exact countableProductPrefixQuotientRestriction_π
    (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) M N hMN

/-- The earned quotient charts identify the depth transformations as an actual natural cube. -/
theorem countableProductDepthNatTrans_quotient_chart (M N : ℕ) (hMN : M ≤ N) :
    Cρ M N hMN ≫ (Q M).hom = (Q N).hom ≫ Pρ M N hMN := by
  apply NatTrans.ext
  funext j
  exact countableProductPrefixQuotientRestriction_comm
    (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) M N hMN

/-- Prefix depth transformations compose on the same original family diagrams. -/
theorem countableProductPrefixDepthNatTrans_comp (L M N : ℕ)
    (hLM : L ≤ M) (hMN : M ≤ N) :
    Pρ M N hMN ≫ Pρ L M hLM = Pρ L N (le_trans hLM hMN) := by
  apply NatTrans.ext
  funext j
  exact countableProductPrefixRestriction_comp
    (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) L M N hLM hMN

/-- Tail depth transformations compose through the same original kernel inclusions. -/
theorem countableProductTailDepthNatTrans_comp (L M N : ℕ)
    (hLM : L ≤ M) (hMN : M ≤ N) :
    Tρ M N hMN ≫ Tρ L M hLM = Tρ L N (le_trans hLM hMN) := by
  apply NatTrans.ext
  funext j
  exact countableProductTailMap_comp
    (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) L M N hLM hMN

/-- Coimage depth transformations compose before any endpoint chart is chosen. -/
theorem countableProductCoimageDepthNatTrans_comp (L M N : ℕ)
    (hLM : L ≤ M) (hMN : M ≤ N) :
    Cρ M N hMN ≫ Cρ L M hLM = Cρ L N (le_trans hLM hMN) := by
  apply NatTrans.ext
  funext j
  exact countableProductPrefixQuotientRestriction_comp
    (K.obj j) (X.obj j) (χ j) (b j) (a j) (hrow j) L M N hLM hMN

/-- The original coimage projection has the same depth-family readout before its endpoint chart. -/
theorem countableProductCoimageDepth_family_original (M N : ℕ) (hMN : M ≤ N)
    {j k : J} (f : j ⟶ k) :
    (πC N).app j ≫ (Cρ M N hMN).app j ≫ (CF M).map f ≫ (Q M).hom.app k =
      K.map f ≫ (πP M).app k := by
  have hp : (πC M).app k ≫ (Q M).hom.app k = (πP M).app k :=
    congrArg (fun α : K ⟶ PF M => α.app k)
      (countableProductCoimageCoefficientProjection_comp K X χ b a hrow hcoeff M)
  calc
    _ = (πC M).app j ≫ (CF M).map f ≫ (Q M).hom.app k := by
      rw [← Category.assoc, countableProductPrefixQuotientRestriction_π]
    _ = K.map f ≫ (πC M).app k ≫ (Q M).hom.app k := by
      rw [← Category.assoc, ← (πC M).naturality f, Category.assoc]
    _ = _ := by rw [hp]

/-- An original product tuple is inserted before quotienting and retains its actual coefficient
map followed by the smaller finite-prefix projection. -/
theorem countableProductCoimageDepth_family_tuple (M N : ℕ) (hMN : M ≤ N)
    {j k : J} (f : j ⟶ k) (i : I) {Z : C} (u : Z ⟶ ∏ᶜ X.obj j i) :
    u ≫ (χ j i).inv ≫ ((πC N).app j).f i ≫ ((Cρ M N hMN).app j).f i ≫
        ((CF M).map f).f i ≫ ((Q M).hom.app k).f i =
      u ≫ Pi.map (X.map f i) ≫ Pi.finitePrefixProjection M (X.obj k i) := by
  have hc : (K.map f).f i ≫ (χ k i).hom = (χ j i).hom ≫ Pi.map (X.map f i) := by
    apply Pi.hom_ext
    intro n
    simpa only [Category.assoc, Pi.map_π] using hcoeff f i n
  have h := congrArg
    (fun g : K.obj j ⟶ (PF M).obj k => g.f i)
      (countableProductCoimageDepth_family_original K X χ b a hrow hcoeff M N hMN f)
  have hi :
      ((πC N).app j).f i ≫ ((Cρ M N hMN).app j).f i ≫
          ((CF M).map f).f i ≫ ((Q M).hom.app k).f i =
        (K.map f).f i ≫ ((πP M).app k).f i := by
    simpa only [comp_f, Category.assoc] using h
  calc
    _ = u ≫ (χ j i).inv ≫ (K.map f).f i ≫ ((πP M).app k).f i := by rw [hi]
    _ = u ≫ (χ j i).inv ≫ (χ j i).hom ≫ Pi.map (X.map f i) ≫
        Pi.finitePrefixProjection M (X.obj k i) := by
          change u ≫ (χ j i).inv ≫ (K.map f).f i ≫ (χ k i).hom ≫
            Pi.finitePrefixProjection M (X.obj k i) = _
          simpa only [Category.assoc] using
            congrArg (fun g : (K.obj j).X i ⟶ ∏ᶜ X.obj k i =>
              u ≫ (χ j i).inv ≫ g ≫ Pi.finitePrefixProjection M (X.obj k i)) hc
    _ = _ := by rw [Iso.inv_hom_id_assoc]

/-- Taking the family map first gives the same original tuple readout through the cube. -/
theorem countableProductCoimageDepth_family_tuple_first (M N : ℕ) (hMN : M ≤ N)
    {j k : J} (f : j ⟶ k) (i : I) {Z : C} (u : Z ⟶ ∏ᶜ X.obj j i) :
    u ≫ (χ j i).inv ≫ ((πC N).app j).f i ≫ ((CF N).map f).f i ≫
        ((Cρ M N hMN).app k).f i ≫ ((Q M).hom.app k).f i =
      u ≫ Pi.map (X.map f i) ≫ Pi.finitePrefixProjection M (X.obj k i) := by
  have hs : ((CF N).map f).f i ≫ ((Cρ M N hMN).app k).f i =
      ((Cρ M N hMN).app j).f i ≫ ((CF M).map f).f i := by
    simpa only [comp_f] using congrArg
      (fun g : (CF N).obj j ⟶ (CF M).obj k => g.f i)
      (countableProductCoimage_depth_family K X χ b a hrow hcoeff M N hMN f)
  calc
    _ = u ≫ (χ j i).inv ≫ ((πC N).app j).f i ≫ ((Cρ M N hMN).app j).f i ≫
        ((CF M).map f).f i ≫ ((Q M).hom.app k).f i := by
          simpa only [Category.assoc] using congrArg
            (fun g : ((CF N).obj j).X i ⟶ ((CF M).obj k).X i =>
              u ≫ (χ j i).inv ≫ ((πC N).app j).f i ≫ g ≫ ((Q M).hom.app k).f i) hs
    _ = _ := countableProductCoimageDepth_family_tuple K X χ b a hrow hcoeff M N hMN f i u

end HomologicalComplex

