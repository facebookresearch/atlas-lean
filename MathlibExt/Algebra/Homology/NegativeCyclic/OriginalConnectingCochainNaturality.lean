/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConnectingCochain
public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnNaturality

/-!
# Original coefficient naturality of the connecting cochain

Compatible maps of the original graded mixed cochains commute with their
canonical product head sections and tail retractions. These two strict
graded squares give the original coefficient square for the degree-one
connecting cochain. Native cocycle-to-shifted-Hom transport gives the same
square for the actual shifted cochain morphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K L : ℤ → CochainComplex C ℤ) (p : ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (η : ∀ w : ℤ, Cochain (L w) (L (w + 1)) (-1))
  (f : ∀ w : ℤ, K w ⟶ L w)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
  (hc' : ∀ w : ℤ, δ (-1) 0 (η w) = 0)
  (hs' : ∀ w : ℤ,
    (η w).comp (η (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
  (hf : ∀ (w a b : ℤ) (h : a + (-1 : ℤ) = b),
    (ε w).v a b h ≫ (f (w + 1)).f b = (f w).f a ≫ (η w).v a b h)

local notation "φ" => negativeColumnSequenceMap K L p ε η f hc hs hc' hs' hf
local notation "SK" => negativeColumnSequence K p ε hc hs
local notation "SL" => negativeColumnSequence L p η hc' hs'
local notation "sK" n => negativeColumnSequence_degreeSplitting K p ε hc hs n
local notation "sL" n => negativeColumnSequence_degreeSplitting L p η hc' hs' n

/-- **Original coefficient square of the canonical graded head sections.**

Let $C$ be Abelian with countable products and let compatible maps of
original closed square-zero mixed cochains give the column morphism
$\phi:S_K\to S_L$. Its canonical product head sections satisfy
$\phi_2^is_K^i=s_L^i\phi_3^i$ in every integer degree.

Source: derived here. -/
theorem originalConnectingHead_naturality (i : ℤ) :
    (sK i).s ≫ φ.τ₂.f i = φ.τ₃.f i ≫ (sL i).s := by
  change weightedHeadSection K p (i + 2) ≫
      Pi.map (weightedMapFamily K L f p (i + 2)) =
    (f p).f (i + 2) ≫ weightedHeadSection L p (i + 2)
  apply Pi.hom_ext
  intro j
  cases j with
  | zero =>
      rw [Category.assoc, Pi.map_π, ← Category.assoc, weightedHeadSection_π_zero,
        Category.assoc, weightedHeadSection_π_zero]
      simp [weightedHeadCoordinateIso, weightedMapFamily, weightedFamily]
  | succ j =>
      rw [Category.assoc, Pi.map_π, ← Category.assoc, weightedHeadSection_π_succ,
        CategoryTheory.Limits.zero_comp, Category.assoc, weightedHeadSection_π_succ,
        CategoryTheory.Limits.comp_zero]

/-- **Original coefficient square of the canonical graded tail retractions.**

For the same actual column morphism $\phi:S_K\to S_L$ of compatible
original mixed cochains, the canonical tail retractions satisfy
$\phi_1^ir_K^i=r_L^i\phi_2^i$ in every integer degree.

Source: derived here. -/
theorem originalConnectingTail_naturality (i : ℤ) :
    φ.τ₂.f i ≫ (sL i).r = (sK i).r ≫ φ.τ₁.f i := by
  change Pi.map (weightedMapFamily K L f p (i + 2)) ≫
      weightedColumnRetraction L p i (i + 2) rfl =
    weightedColumnRetraction K p i (i + 2) rfl ≫
      Pi.map (weightedMapFamily K L f (p + 1) i)
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, weightedColumnRetraction_π, ← Category.assoc, Pi.map_π]
  conv_rhs => rw [Category.assoc, Pi.map_π, ← Category.assoc, weightedColumnRetraction_π]
  simp [weightedColumnIso, weightedMapFamily, weightedFamily, Category.assoc]

/-- **Original noninvertible coefficient square of the connecting components.**

For compatible original mixed cochains over an Abelian category with
countable products, let $B_K^i,B_L^i$ be their original connecting
components and $\phi$ their actual column morphism. Then
$\phi_1^{i+1}B_K^i=B_L^i\phi_3^i$ without an invertibility hypothesis.

Source: derived here. -/
theorem originalConnectingComponent_naturality (i : ℤ) :
    originalConnectingComponent K p ε hc hs i ≫ φ.τ₁.f (i + 1) =
      φ.τ₃.f i ≫ originalConnectingComponent L p η hc' hs' i := by
  simp only [originalConnectingComponent, Category.assoc]
  have hcomm := congrArg (fun m => (sK i).s ≫ m ≫ (sL (i + 1)).r)
    (φ.τ₂.comm i (i + 1)).symm
  have hhead := congrArg
    (fun m => m ≫ SL.X₂.d i (i + 1) ≫ (sL (i + 1)).r)
    (originalConnectingHead_naturality K L p ε η f hc hs hc' hs' hf i)
  calc
    _ = (sK i).s ≫ SK.X₂.d i (i + 1) ≫ φ.τ₂.f (i + 1) ≫
        (sL (i + 1)).r := by rw [← originalConnectingTail_naturality]
    _ = (sK i).s ≫ φ.τ₂.f i ≫ SL.X₂.d i (i + 1) ≫
        (sL (i + 1)).r := by simpa only [Category.assoc] using hcomm
    _ = φ.τ₃.f i ≫ (sL i).s ≫ SL.X₂.d i (i + 1) ≫
        (sL (i + 1)).r := by simpa only [Category.assoc] using hhead

/-- **Original coefficient square of the degree-one connecting cocycles.**

For the same compatible original mixed cochains and actual column map
$\phi:S_K\to S_L$, the original connecting cocycles satisfy
$B_K\phi_1=\phi_3B_L$ under native postcomposition and precomposition.

Source: derived here. -/
theorem originalConnectingCocycle_naturality :
    Cocycle.postcomp (originalConnectingCocycle K p ε hc hs) φ.τ₁ =
      Cocycle.precomp (originalConnectingCocycle L p η hc' hs') φ.τ₃ := by
  ext i j hij
  have hdegree : i + 1 = j := hij
  subst j
  have h := originalConnectingComponent_naturality K L p ε η f hc hs hc' hs' hf i
  simpa [originalConnectingCocycle, originalConnectingCochain, Cocycle.postcomp,
    Cocycle.precomp, Cochain.comp_v, HomologicalComplex.XIsoOfEq_hom_naturality,
    Category.assoc] using h

/-- **Actual shifted-cochain coefficient square for the original B morphism.**

For compatible original mixed cochains and their actual column morphism
$\phi:S_K\to S_L$, the original native shifted B morphisms satisfy
$\phi_1[1]B_K=B_L\phi_3$. The square is transported from the actual
degree-one cocycles, with their original product splittings.

Source: derived here. -/
theorem originalConnectingMorphism_naturality :
    originalConnectingMorphism K p ε hc hs ≫
        (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map φ.τ₁ =
      φ.τ₃ ≫ originalConnectingMorphism L p η hc' hs' := by
  have h := congrArg (fun z => Cocycle.equivHomShift.symm z)
    (originalConnectingCocycle_naturality K L p ε η f hc hs hc' hs' hf)
  simpa only [originalConnectingMorphism, Cocycle.equivHomShift_symm_postcomp,
    Cocycle.equivHomShift_symm_precomp] using h

end CochainComplex.NegativeCyclic
