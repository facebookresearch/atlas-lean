/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.CountablePrefixQuotient
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Native finite-prefix quotients of product complexes

In specified countable-product coordinates, a differential with finite
earlier-row formulas preserves equality of finite prefixes. The original
differential therefore gives a computed complex on each finite prefix,
and the original prefix projections form a cochain morphism onto it.
Its native kernel and cokernel provide the actual tail and prefix quotient.

The formulas retain the original complex and degreewise product charts.
No upper column bound or preservation of countable products by a target
functor is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe uC vC uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C]

section PrefixComplex

variable [Preadditive C]
  {I : Type uI} {c : ComplexShape I}
  (K : HomologicalComplex C c) (X : I → ℕ → C)
  [∀ i, HasProduct (X i)] (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
  (b : ∀ i j n, X i n ⟶ X j n)
  (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
  (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
    (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
      ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))
  (N : ℕ) [∀ i, HasProduct (fun k : Fin N => X i k.val)]

/-- The original finite-prefix projection in its specified product chart. -/
def productPrefixProjection (i : I) : K.X i ⟶ ∏ᶜ (fun k : Fin N => X i k.val) :=
  (χ i).hom ≫ Pi.finitePrefixProjection N (X i)

/-- Zero extension of the original finite prefix through its specified product chart. -/
def productPrefixSection (i : I) : (∏ᶜ (fun k : Fin N => X i k.val)) ⟶ K.X i :=
  Pi.finitePrefixSection N (X i) ≫ (χ i).inv

local notation "p" i => productPrefixProjection K X χ N i
local notation "s" i => productPrefixSection K X χ N i

private theorem productPrefixSection_projection (i : I) : s i ≫ p i = 𝟙 _ := by
  simp only [productPrefixSection, productPrefixProjection, Category.assoc,
    Iso.inv_hom_id_assoc]
  exact Pi.finitePrefixSection_projection N (X i)

private theorem productPrefixProjection_rows (i : I) {Z : C} (f g : Z ⟶ K.X i)
    (hf : f ≫ p i = g ≫ p i) (n : ℕ) (hn : n < N) :
    f ≫ (χ i).hom ≫ Pi.π (X i) n = g ≫ (χ i).hom ≫ Pi.π (X i) n := by
  have h := congrArg (fun t => t ≫ Pi.π (fun k : Fin N => X i k.val) ⟨n, hn⟩) hf
  simpa only [productPrefixProjection, Pi.finitePrefixProjection, Category.assoc,
    Pi.map'_comp_π, Category.comp_id] using h

include hrow in
/-- Actual finite earlier-row differential formulas transport equality
of the original prefix projections. -/
theorem productPrefixDifferential_determined (i j : I) {Z : C} (f g : Z ⟶ K.X i)
    (hf : f ≫ p i = g ≫ p i) :
    f ≫ K.d i j ≫ p j = g ≫ K.d i j ≫ p j := by
  have hr := productPrefixProjection_rows K X χ N i f g hf
  apply Pi.hom_ext
  intro n
  simp only [productPrefixProjection, Pi.finitePrefixProjection, Category.assoc,
    Pi.map'_comp_π, Category.comp_id]
  simp only [hrow i j n.val, Preadditive.comp_add, Preadditive.comp_sum, Category.assoc]
  rw [reassoc_of% (hr n.val n.isLt)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [reassoc_of% (hr k.val (lt_trans k.isLt n.isLt))]

/-- The computed finite-prefix differential is the original differential
between zero extension and the actual prefix projection. -/
def countableProductPrefix : HomologicalComplex C c where
  X i := ∏ᶜ (fun k : Fin N => X i k.val)
  d i j := s i ≫ K.d i j ≫ p j
  shape i j hij := by simp only [K.shape i j hij, zero_comp, comp_zero]
  d_comp_d' i j k _ _ := by
    have hp : ((s i ≫ K.d i j) ≫ p j ≫ s j) ≫ p j = (s i ≫ K.d i j) ≫ p j := by
      simp only [Category.assoc, productPrefixSection_projection, Category.comp_id]
    have hd := productPrefixDifferential_determined K X χ b a hrow N j k
      ((s i ≫ K.d i j) ≫ p j ≫ s j) (s i ≫ K.d i j) hp
    calc
      _ = (s i ≫ K.d i j) ≫ K.d j k ≫ p k := by
        simpa only [Category.assoc] using hd
      _ = 0 := by rw [Category.assoc, K.d_comp_d_assoc, comp_zero]

/-- The original finite-prefix projections give the actual morphism
of complexes, including all original differentials. -/
def countableProductPrefixProjection : K ⟶ countableProductPrefix K X χ b a hrow N where
  f i := p i
  comm' i j _ := by
    have hp : (p i ≫ s i) ≫ p i = (𝟙 (K.X i)) ≫ p i := by
      simp only [Category.assoc, productPrefixSection_projection, Category.comp_id,
        Category.id_comp]
    simpa only [countableProductPrefix, Category.assoc, Category.id_comp] using
      (productPrefixDifferential_determined K X χ b a hrow N i j
        (p i ≫ s i) (𝟙 (K.X i)) hp)

/-- Every component is the original projection in its specified product chart. -/
@[simp]
theorem countableProductPrefixProjection_f (i : I) :
    (countableProductPrefixProjection K X χ b a hrow N).f i =
      (χ i).hom ≫ Pi.finitePrefixProjection N (X i) := rfl

instance countableProductPrefixProjection_epi :
    Epi (countableProductPrefixProjection K X χ b a hrow N) :=
  epi_of_epi_f _ (fun i => epi_of_epi_fac (productPrefixSection_projection K X χ N i))

end PrefixComplex

section Quotient

variable [Abelian C]
  {I : Type uI} {c : ComplexShape I}
  (K : HomologicalComplex C c) (X : I → ℕ → C)
  [∀ i, HasProduct (X i)] (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
  (b : ∀ i j n, X i n ⟶ X j n)
  (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
  (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
    (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
      ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))
  (N : ℕ) [∀ i, HasProduct (fun k : Fin N => X i k.val)]

/-- The native quotient by the actual tail kernel is the computed
finite-prefix complex. -/
def countableProductPrefixQuotientIso :
    cokernel (kernel.ι (countableProductPrefixProjection K X χ b a hrow N)) ≅
      countableProductPrefix K X χ b a hrow N :=
  asIso (Abelian.factorThruCoimage (countableProductPrefixProjection K X χ b a hrow N))

/-- The actual quotient comparison retains the original cochain
projection onto the finite-prefix complex. -/
@[reassoc (attr := simp)]
theorem countableProductPrefixQuotientIso_π_hom :
    cokernel.π (kernel.ι (countableProductPrefixProjection K X χ b a hrow N)) ≫
        (countableProductPrefixQuotientIso K X χ b a hrow N).hom =
      countableProductPrefixProjection K X χ b a hrow N :=
  Abelian.coimage.fac (countableProductPrefixProjection K X χ b a hrow N)

end Quotient

end HomologicalComplex
