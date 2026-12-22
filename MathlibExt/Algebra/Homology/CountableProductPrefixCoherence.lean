/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductTail
public import Mathlib.CategoryTheory.Functor.Const

/-!
# Depth coherence of the original countable-product prefix complexes

For L ≤ M ≤ N, restriction from N to M and then L is the same original
restriction from N to L. The corresponding native tail inclusions and
coimage maps have the same composition law. The actual coimage charts
identify those maps with the computed finite-prefix restrictions.

The integer-stage prefix and quotient diagrams use their actual nonnegative
prefix lengths. They retain the original cochain projections, with no upper
support bound or comparison of a functor image with a countable product.
-/

@[expose] public noncomputable section

set_option autoImplicit false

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

local notation "P" N => countableProductPrefix K X χ b a hrow N
local notation "p" N => countableProductPrefixProjection K X χ b a hrow N
local notation "ρ" N M h => countableProductPrefixRestriction K X χ b a hrow N M h
local notation "t" N M h => countableProductTailMap K X χ b a hrow N M h
local notation "q" N => countableProductPrefixQuotientIso K X χ b a hrow N

/-- Restriction retains each original finite product projection. -/
@[reassoc (attr := simp)]
theorem productPrefixRestrictionComponent_π (M N : ℕ) (hMN : M ≤ N) (i : I) (k : Fin M) :
    productPrefixRestrictionComponent X M N hMN i ≫
        Pi.π (fun j : Fin M => X i j.val) k =
      Pi.π (fun j : Fin N => X i j.val) ⟨k.val, lt_of_lt_of_le k.isLt hMN⟩ := by
  simp only [productPrefixRestrictionComponent, Pi.map'_comp_π, Category.comp_id]

/-- The finite product components compose along the actual depth inclusions. -/
theorem productPrefixRestrictionComponent_comp (L M N : ℕ)
    (hLM : L ≤ M) (hMN : M ≤ N) (i : I) :
    productPrefixRestrictionComponent X M N hMN i ≫
        productPrefixRestrictionComponent X L M hLM i =
      productPrefixRestrictionComponent X L N (le_trans hLM hMN) i := by
  apply Pi.hom_ext
  intro k
  simp only [Category.assoc, productPrefixRestrictionComponent_π,
    productPrefixRestrictionComponent_π_assoc]

/-- Restriction at the same depth is the identity of the actual prefix complex. -/
@[simp]
theorem countableProductPrefixRestriction_self (N : ℕ) :
    ρ N N (le_refl N) = 𝟙 (P N) := by
  apply (cancel_epi (p N)).mp
  simp only [countableProductPrefixProjection_restriction, Category.comp_id]

/-- The actual cochain restrictions compose for L ≤ M ≤ N. -/
@[reassoc]
theorem countableProductPrefixRestriction_comp (L M N : ℕ)
    (hLM : L ≤ M) (hMN : M ≤ N) :
    ρ M N hMN ≫ ρ L M hLM = ρ L N (le_trans hLM hMN) := by
  apply (cancel_epi (p N)).mp
  simp only [Category.assoc, countableProductPrefixProjection_restriction,
    countableProductPrefixProjection_restriction_assoc]

/-- Each depth restriction is epic because the original smaller projection is epic. -/
instance countableProductPrefixRestriction_epi (M N : ℕ) (hMN : M ≤ N) :
    Epi (ρ M N hMN) :=
  epi_of_epi_fac (countableProductPrefixProjection_restriction K X χ b a hrow M N hMN)

/-- The same native kernel inclusion identifies the tail map at equal depths. -/
@[simp]
theorem countableProductTailMap_self (N : ℕ) :
    t N N (le_refl N) = 𝟙 (kernel (p N)) := by
  apply (cancel_mono (kernel.ι (p N))).mp
  simp only [countableProductTailMap_ι, Category.id_comp]

/-- Native tail inclusions compose along the same actual depth restrictions. -/
@[reassoc]
theorem countableProductTailMap_comp (L M N : ℕ) (hLM : L ≤ M) (hMN : M ≤ N) :
    t M N hMN ≫ t L M hLM = t L N (le_trans hLM hMN) := by
  apply (cancel_mono (kernel.ι (p L))).mp
  simp only [Category.assoc, countableProductTailMap_ι]

/-- The original commuting projection square induces the native coimage restriction. -/
def countableProductPrefixQuotientRestriction (M N : ℕ) (hMN : M ≤ N) :
    cokernel (kernel.ι (p N)) ⟶ cokernel (kernel.ι (p M)) :=
  (Abelian.coim (C := HomologicalComplex C c)).map
    (Arrow.homMk (𝟙 K) (ρ M N hMN) (by
      simpa only [Category.id_comp] using
        (countableProductPrefixProjection_restriction K X χ b a hrow M N hMN).symm))

local notation "Qρ" M N h => countableProductPrefixQuotientRestriction K X χ b a hrow M N h

/-- The native quotient map retains the original ambient identity before quotienting. -/
@[reassoc (attr := simp)]
theorem countableProductPrefixQuotientRestriction_π (M N : ℕ) (hMN : M ≤ N) :
    cokernel.π (kernel.ι (p N)) ≫ Qρ M N hMN = cokernel.π (kernel.ι (p M)) := by
  simpa only [Category.id_comp] using
    (show cokernel.π (kernel.ι (p N)) ≫ Qρ M N hMN =
      (𝟙 K) ≫ cokernel.π (kernel.ι (p M)) from cokernel.π_desc _ _ _)

/-- The computed coimage charts give the original finite-prefix restriction square. -/
@[reassoc]
theorem countableProductPrefixQuotientRestriction_comm (M N : ℕ) (hMN : M ≤ N) :
    Qρ M N hMN ≫ (q M).hom = (q N).hom ≫ ρ M N hMN := by
  apply (cancel_epi (cokernel.π (kernel.ι (p N)))).mp
  simp only [Category.assoc, countableProductPrefixQuotientRestriction_π,
    countableProductPrefixQuotientIso_π_hom,
    countableProductPrefixQuotientIso_π_hom_assoc,
    countableProductPrefixProjection_restriction]

/-- The quotient restriction is the actual restriction in the earned quotient charts. -/
theorem countableProductPrefixQuotientRestriction_eq_chart (M N : ℕ) (hMN : M ≤ N) :
    Qρ M N hMN = (q N).hom ≫ ρ M N hMN ≫ (q M).inv := by
  apply (cancel_mono (q M).hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    countableProductPrefixQuotientRestriction_comm K X χ b a hrow M N hMN

/-- The actual native quotient restriction at equal depth is the identity. -/
@[simp]
theorem countableProductPrefixQuotientRestriction_self (N : ℕ) :
    Qρ N N (le_refl N) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (kernel.ι (p N)))).mp
  simp only [countableProductPrefixQuotientRestriction_π, Category.comp_id]

/-- The native coimage maps compose for L ≤ M ≤ N before using any quotient chart. -/
@[reassoc]
theorem countableProductPrefixQuotientRestriction_comp (L M N : ℕ)
    (hLM : L ≤ M) (hMN : M ≤ N) :
    Qρ M N hMN ≫ Qρ L M hLM = Qρ L N (le_trans hLM hMN) := by
  apply (cancel_epi (cokernel.π (kernel.ι (p N)))).mp
  simp only [Category.assoc, countableProductPrefixQuotientRestriction_π,
    countableProductPrefixQuotientRestriction_π_assoc]

/-- Every actual quotient restriction is epic, through its computed finite-prefix charts. -/
instance countableProductPrefixQuotientRestriction_epi (M N : ℕ) (hMN : M ≤ N) :
    Epi (Qρ M N hMN) := by
  rw [countableProductPrefixQuotientRestriction_eq_chart]
  infer_instance

/-- All integer stages of the actual prefix complex form the depth restriction diagram. -/
def countableProductPrefixFunctor : OrderDual ℤ ⥤ HomologicalComplex C c where
  obj i := P (i : ℤ).toNat
  map {i j} f := ρ (j : ℤ).toNat (i : ℤ).toNat
    (show (j : ℤ).toNat ≤ (i : ℤ).toNat from by
      have h : (j : ℤ) ≤ (i : ℤ) := leOfHom f
      omega)
  map_id i := countableProductPrefixRestriction_self K X χ b a hrow (i : ℤ).toNat
  map_comp {i j k} f g :=
    (countableProductPrefixRestriction_comp K X χ b a hrow
      (k : ℤ).toNat (j : ℤ).toNat (i : ℤ).toNat
      (by have h : (k : ℤ) ≤ (j : ℤ) := leOfHom g; omega)
      (by have h : (j : ℤ) ≤ (i : ℤ) := leOfHom f; omega)).symm

/-- The original ambient projections are natural in the actual integer depth diagram. -/
def countableProductPrefixProjectionNatTrans :
    (Functor.const (OrderDual ℤ)).obj K ⟶ countableProductPrefixFunctor K X χ b a hrow where
  app i := p (i : ℤ).toNat
  naturality i j f := by
    simpa only [Functor.const_obj_map, Category.id_comp] using
      (countableProductPrefixProjection_restriction K X χ b a hrow
        (j : ℤ).toNat (i : ℤ).toNat
        (by have h : (j : ℤ) ≤ (i : ℤ) := leOfHom f; omega)).symm

/-- The same native coimage quotients form the integer-stage quotient diagram. -/
def countableProductPrefixQuotientFunctor : OrderDual ℤ ⥤ HomologicalComplex C c where
  obj i := cokernel (kernel.ι (p (i : ℤ).toNat))
  map {i j} f := Qρ (j : ℤ).toNat (i : ℤ).toNat
    (show (j : ℤ).toNat ≤ (i : ℤ).toNat from by
      have h : (j : ℤ) ≤ (i : ℤ) := leOfHom f
      omega)
  map_id i := countableProductPrefixQuotientRestriction_self K X χ b a hrow (i : ℤ).toNat
  map_comp {i j k} f g :=
    (countableProductPrefixQuotientRestriction_comp K X χ b a hrow
      (k : ℤ).toNat (j : ℤ).toNat (i : ℤ).toNat
      (by have h : (k : ℤ) ≤ (j : ℤ) := leOfHom g; omega)
      (by have h : (j : ℤ) ≤ (i : ℤ) := leOfHom f; omega)).symm

/-- The earned original coimage charts identify the actual integer-stage diagrams. -/
def countableProductPrefixQuotientNatIso :
    countableProductPrefixQuotientFunctor K X χ b a hrow ≅
      countableProductPrefixFunctor K X χ b a hrow :=
  NatIso.ofComponents (fun i => q (i : ℤ).toNat) (by
    intro i j f
    exact countableProductPrefixQuotientRestriction_comm K X χ b a hrow
      (j : ℤ).toNat (i : ℤ).toNat
      (by have h : (j : ℤ) ≤ (i : ℤ) := leOfHom f; omega))

/-- Before the actual quotient charts, the literal quotient projections are natural in depth. -/
def countableProductPrefixQuotientProjectionNatTrans :
    (Functor.const (OrderDual ℤ)).obj K ⟶
      countableProductPrefixQuotientFunctor K X χ b a hrow where
  app i := cokernel.π (kernel.ι (p (i : ℤ).toNat))
  naturality i j f := by
    simpa only [Functor.const_obj_map, Category.id_comp] using
      (countableProductPrefixQuotientRestriction_π K X χ b a hrow
        (j : ℤ).toNat (i : ℤ).toNat
        (by have h : (j : ℤ) ≤ (i : ℤ) := leOfHom f; omega)).symm

/-- The native quotient projections followed by the earned charts
are the same original ambient projections. -/
theorem countableProductPrefixQuotientProjectionNatTrans_comp :
    countableProductPrefixQuotientProjectionNatTrans K X χ b a hrow ≫
        (countableProductPrefixQuotientNatIso K X χ b a hrow).hom =
      countableProductPrefixProjectionNatTrans K X χ b a hrow := by
  apply NatTrans.ext
  funext i
  exact countableProductPrefixQuotientIso_π_hom K X χ b a hrow (i : ℤ).toNat

end HomologicalComplex

