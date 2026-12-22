/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductPrefix
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# The native tail diagram of a countable product complex

Restriction between two finite prefixes commutes with their computed
differentials because both projections come from the original complex.
The native kernels of these projections therefore form a monomorphic
diagram of tails. Integer stages use their nonnegative prefix length,
so all stages occur without an upper bound.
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

/-- The native component restriction from the larger finite prefix to the smaller one. -/
def productPrefixRestrictionComponent (N M : ℕ) (hNM : N ≤ M) (i : I) :
    (∏ᶜ (fun k : Fin M => X i k.val)) ⟶ ∏ᶜ (fun k : Fin N => X i k.val) :=
  Pi.map' (fun k : Fin N => (⟨k.val, lt_of_lt_of_le k.isLt hNM⟩ : Fin M)) (fun _ => 𝟙 _)

private theorem productPrefixProjection_restriction_component
    (N M : ℕ) (hNM : N ≤ M) (i : I) :
    (countableProductPrefixProjection K X χ b a hrow M).f i ≫
        productPrefixRestrictionComponent X N M hNM i =
      (countableProductPrefixProjection K X χ b a hrow N).f i := by
  apply Pi.hom_ext
  intro k
  simp only [countableProductPrefixProjection_f, productPrefixRestrictionComponent,
    Pi.finitePrefixProjection, Category.assoc, Pi.map'_comp_π, Category.comp_id]

/-- Restrict the computed larger prefix to the smaller original prefix. -/
def countableProductPrefixRestriction (N M : ℕ) (hNM : N ≤ M) :
    countableProductPrefix K X χ b a hrow M ⟶ countableProductPrefix K X χ b a hrow N where
  f i := productPrefixRestrictionComponent X N M hNM i
  comm' i j _ := by
    let pM := countableProductPrefixProjection K X χ b a hrow M
    let pN := countableProductPrefixProjection K X χ b a hrow N
    let ρi := productPrefixRestrictionComponent X N M hNM i
    let ρj := productPrefixRestrictionComponent X N M hNM j
    letI : Epi (pM.f i) := by
      change Epi ((χ i).hom ≫ Pi.finitePrefixProjection M (X i))
      infer_instance
    apply (cancel_epi (pM.f i)).1
    change pM.f i ≫ (ρi ≫ (countableProductPrefix K X χ b a hrow N).d i j) =
      pM.f i ≫ ((countableProductPrefix K X χ b a hrow M).d i j ≫ ρj)
    calc
      _ = pN.f i ≫ (countableProductPrefix K X χ b a hrow N).d i j := by
        rw [← Category.assoc, productPrefixProjection_restriction_component]
      _ = K.d i j ≫ pN.f j := pN.comm i j
      _ = K.d i j ≫ pM.f j ≫ ρj := by
        rw [productPrefixProjection_restriction_component]
      _ = _ := (pM.comm_assoc i j ρj).symm

/-- Restricting the actual larger cochain projection recovers the
original smaller cochain projection. -/
@[reassoc (attr := simp)]
theorem countableProductPrefixProjection_restriction (N M : ℕ) (hNM : N ≤ M) :
    countableProductPrefixProjection K X χ b a hrow M ≫
        countableProductPrefixRestriction K X χ b a hrow N M hNM =
      countableProductPrefixProjection K X χ b a hrow N := by
  apply HomologicalComplex.hom_ext
  intro i
  exact productPrefixProjection_restriction_component K X χ b a hrow N M hNM i

/-- The native larger tail maps into the smaller tail by the identity
on the original ambient complex. -/
def countableProductTailMap (N M : ℕ) (hNM : N ≤ M) :
    kernel (countableProductPrefixProjection K X χ b a hrow M) ⟶
      kernel (countableProductPrefixProjection K X χ b a hrow N) :=
  kernel.map _ _ (𝟙 K) (countableProductPrefixRestriction K X χ b a hrow N M hNM)
    (by simpa only [Category.id_comp] using
      countableProductPrefixProjection_restriction K X χ b a hrow N M hNM)

/-- Every native tail map retains the original inclusion into the ambient complex. -/
@[reassoc (attr := simp)]
theorem countableProductTailMap_ι (N M : ℕ) (hNM : N ≤ M) :
    countableProductTailMap K X χ b a hrow N M hNM ≫
        kernel.ι (countableProductPrefixProjection K X χ b a hrow N) =
      kernel.ι (countableProductPrefixProjection K X χ b a hrow M) := by
  simp only [countableProductTailMap, kernel.map_ι, Category.comp_id]

instance countableProductTailMap_mono (N M : ℕ) (hNM : N ≤ M) :
    Mono (countableProductTailMap K X χ b a hrow N M hNM) :=
  mono_of_mono_fac (countableProductTailMap_ι K X χ b a hrow N M hNM)

private theorem toNat_le_of_dual_hom {i j : OrderDual ℤ} (f : i ⟶ j) :
    (j : ℤ).toNat ≤ (i : ℤ).toNat := by
  have h : (j : ℤ) ≤ (i : ℤ) := leOfHom f
  omega

/-- The original native kernels form the integer-indexed diagram of
product tails, using all finite prefixes without an upper bound. -/
def countableProductTailFunctor : OrderDual ℤ ⥤ HomologicalComplex C c where
  obj i := kernel (countableProductPrefixProjection K X χ b a hrow (i : ℤ).toNat)
  map {i j} f := countableProductTailMap K X χ b a hrow (j : ℤ).toNat (i : ℤ).toNat
    (show (j : ℤ).toNat ≤ (i : ℤ).toNat from by exact toNat_le_of_dual_hom f)
  map_id i := by
    apply (cancel_mono (kernel.ι
      (countableProductPrefixProjection K X χ b a hrow (i : ℤ).toNat))).1
    simp only [countableProductTailMap_ι, Category.id_comp]
  map_comp {i j k} f g := by
    apply (cancel_mono (kernel.ι
      (countableProductPrefixProjection K X χ b a hrow (k : ℤ).toNat))).1
    simp only [Category.assoc, countableProductTailMap_ι]

/-- Every map of the original countable-product tail diagram is monic. -/
instance countableProductTailFunctor_map_mono {i j : OrderDual ℤ} (f : i ⟶ j) :
    Mono ((countableProductTailFunctor K X χ b a hrow).map f) := by
  change Mono (countableProductTailMap K X χ b a hrow (j : ℤ).toNat (i : ℤ).toNat
    (toNat_le_of_dual_hom f))
  infer_instance

end HomologicalComplex
