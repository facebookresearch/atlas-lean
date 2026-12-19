/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductBandQuotient

/-!
# Naturality of finite-band quotient charts at both cutoffs

A simultaneous decrease of the two cutoffs gives the original maps between
the corresponding product tails. Their cokernel map, transported through
the computed finite-band charts, is a morphism of the finite-band complexes.
The original tail projection characterizes that map.

These maps preserve identity and composition and give morphisms of the
actual short exact sequences. The native connecting morphisms are natural
for both changing endpoints; no coordinate or boundary equation is assumed.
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
  (M N : ℕ) (hMN : M ≤ N) (M' N' : ℕ) (hM'N' : M' ≤ N')
  (hM'M : M' ≤ M) (hN'N : N' ≤ N)

local notation "t" L U h => countableProductTailMap K X χ b a hrow L U h
local notation "q" L U h => countableProductTailQuotientIso K X χ b a hrow L U h
local notation "p" L U => countableProductBandProjection K X χ b a hrow L U

/-- The original tail square commutes when both cutoffs decrease. -/
theorem countableProductTailMap_interval_square :
    t M N hMN ≫ t M' M hM'M = t N' N hN'N ≫ t M' N' hM'N' := by
  apply (cancel_mono (kernel.ι
    (countableProductPrefixProjection K X χ b a hrow M'))).1
  simp only [Category.assoc, countableProductTailMap_ι]

/-- The map between computed bands is the original cokernel map in the canonical charts. -/
def countableProductBandIntervalMap :
    countableProductBand K X χ b a hrow M N ⟶
      countableProductBand K X χ b a hrow M' N' :=
  (q M N hMN).inv ≫
    cokernel.map (t M N hMN) (t M' N' hM'N') (t N' N hN'N) (t M' M hM'M)
      (countableProductTailMap_interval_square K X χ b a hrow M N hMN M' N'
        hM'N' hM'M hN'N) ≫
    (q M' N' hM'N').hom

/-- The original smaller-tail projection characterizes the computed interval map. -/
@[reassoc (attr := simp)]
theorem countableProductBandIntervalMap_projection :
    p M N ≫ countableProductBandIntervalMap K X χ b a hrow M N hMN M' N'
        hM'N' hM'M hN'N =
      t M' M hM'M ≫ p M' N' := by
  simp only [countableProductBandIntervalMap, Category.assoc,
    countableProductTailQuotientIso_projection_inv_assoc, cokernel.map,
    cokernel.π_desc_assoc, countableProductTailQuotientIso_π_hom,
    countableProductTailQuotientIso_π_hom_assoc]

/-- The interval map for unchanged endpoints is the identity of the computed band. -/
@[simp]
theorem countableProductBandIntervalMap_id :
    countableProductBandIntervalMap K X χ b a hrow M N hMN M N hMN
      (le_refl M) (le_refl N) = 𝟙 _ := by
  apply (cancel_epi (p M N)).1
  simp only [countableProductBandIntervalMap_projection,
    countableProductTailMap_self, Category.id_comp, Category.comp_id]

/-- Endpoint-decreasing interval maps compose through the original tail maps. -/
theorem countableProductBandIntervalMap_comp
    (M'' N'' : ℕ) (hM''N'' : M'' ≤ N'') (hM''M' : M'' ≤ M') (hN''N' : N'' ≤ N') :
    countableProductBandIntervalMap K X χ b a hrow M N hMN M' N'
        hM'N' hM'M hN'N ≫
      countableProductBandIntervalMap K X χ b a hrow M' N' hM'N' M'' N''
        hM''N'' hM''M' hN''N' =
      countableProductBandIntervalMap K X χ b a hrow M N hMN M'' N''
        hM''N'' (le_trans hM''M' hM'M) (le_trans hN''N' hN'N) := by
  apply (cancel_epi (p M N)).1
  simp only [Category.assoc, countableProductBandIntervalMap_projection_assoc,
    countableProductBandIntervalMap_projection]
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ p M'' N'')
      (countableProductTailMap_comp K X χ b a hrow M'' M' M hM''M' hM'M)

/-- The original cutoff maps and computed band map form a morphism of short exact sequences. -/
def countableProductBandIntervalSequenceMap :
    countableProductBandSequence K X χ b a hrow M N hMN ⟶
      countableProductBandSequence K X χ b a hrow M' N' hM'N' where
  τ₁ := t N' N hN'N
  τ₂ := t M' M hM'M
  τ₃ := countableProductBandIntervalMap K X χ b a hrow M N hMN M' N'
    hM'N' hM'M hN'N
  comm₁₂ := (countableProductTailMap_interval_square K X χ b a hrow M N hMN M' N'
    hM'N' hM'M hN'N).symm
  comm₂₃ := (countableProductBandIntervalMap_projection K X χ b a hrow M N hMN M' N'
    hM'N' hM'M hN'N).symm

/-- Both-endpoint interval maps retain the original native connecting morphisms. -/
theorem countableProductBandIntervalMap_δ (i j : I) (hij : c.Rel i j) :
    (countableProductBandSequence_shortExact K X χ b a hrow M N hMN).δ i j hij ≫
        homologyMap (t N' N hN'N) j =
      homologyMap
        (countableProductBandIntervalMap K X χ b a hrow M N hMN M' N'
          hM'N' hM'M hN'N) i ≫
        (countableProductBandSequence_shortExact K X χ b a hrow M' N' hM'N').δ i j hij :=
  HomologySequence.δ_naturality
    (countableProductBandIntervalSequenceMap K X χ b a hrow M N hMN M' N'
      hM'N' hM'M hN'N)
    (countableProductBandSequence_shortExact K X χ b a hrow M N hMN)
    (countableProductBandSequence_shortExact K X χ b a hrow M' N' hM'N') i j hij

end HomologicalComplex

