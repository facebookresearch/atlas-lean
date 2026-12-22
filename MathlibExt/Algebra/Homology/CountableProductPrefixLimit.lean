/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductPrefixCoherence
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# The inverse limit of the original product-prefix complexes

The original complex is the limit of all its computed finite prefixes.
At each degree, a compatible cone determines the original Nat product
coordinate by reading it at the stage of length one more than its index.
Product universality reconstructs the degree object. Native pointwise
limit formation for complexes retains the original differential and all
original cochain projection maps.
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

local notation "F" => countableProductPrefixFunctor K X χ b a hrow
local notation "p" N => countableProductPrefixProjection K X χ b a hrow N

/-- The original complex and all its native prefix projections form the limit cone. -/
def countableProductPrefixCone : Cone F where
  pt := K
  π := countableProductPrefixProjectionNatTrans K X χ b a hrow

/-- Read coordinate `n` from the original prefix of length `n+1`. -/
def countableProductPrefixConeCoordinate (i : I)
    (s : Cone (F ⋙ eval C c i)) (n : ℕ) : s.pt ⟶ X i n :=
  s.π.app (Int.ofNat (n + 1) : OrderDual ℤ) ≫
    Pi.π (fun k : Fin (n + 1) => X i k.val) (Fin.last n)

/-- Cone compatibility identifies the same coordinate in every prefix that contains it. -/
theorem countableProductPrefixConeCoordinate_eq (i : I)
    (s : Cone (F ⋙ eval C c i)) (z : OrderDual ℤ) (k : Fin (z : ℤ).toNat) :
    countableProductPrefixConeCoordinate K X χ b a hrow i s k.val =
      s.π.app z ≫ Pi.π (fun l : Fin (z : ℤ).toNat => X i l.val) k := by
  have hk := k.isLt
  let f : z ⟶ (Int.ofNat (k.val + 1) : OrderDual ℤ) :=
    homOfLE (show Int.ofNat (k.val + 1) ≤ (z : ℤ) from by omega)
  have h := congrArg
    (fun g : s.pt ⟶ ∏ᶜ (fun l : Fin (k.val + 1) => X i l.val) =>
      g ≫ Pi.π (fun l : Fin (k.val + 1) => X i l.val) (Fin.last k.val)) (s.w f)
  change (s.π.app z ≫
      productPrefixRestrictionComponent X (k.val + 1) (z : ℤ).toNat
        (Nat.succ_le_of_lt k.isLt) i) ≫
      Pi.π (fun l : Fin (k.val + 1) => X i l.val) (Fin.last k.val) =
    s.π.app (Int.ofNat (k.val + 1) : OrderDual ℤ) ≫
      Pi.π (fun l : Fin (k.val + 1) => X i l.val) (Fin.last k.val) at h
  simpa only [countableProductPrefixConeCoordinate, Category.assoc,
    productPrefixRestrictionComponent_π, Fin.val_last] using h.symm

/-- The original product chart reconstructs a compatible degreewise cone. -/
def countableProductPrefixComponentLift (i : I)
    (s : Cone (F ⋙ eval C c i)) : s.pt ⟶ K.X i :=
  Pi.lift (countableProductPrefixConeCoordinate K X χ b a hrow i s) ≫ (χ i).inv

/-- Reconstruction recovers every original finite-prefix map. -/
theorem countableProductPrefixComponentLift_fac (i : I)
    (s : Cone (F ⋙ eval C c i)) (z : OrderDual ℤ) :
    countableProductPrefixComponentLift K X χ b a hrow i s ≫ (p (z : ℤ).toNat).f i =
      s.π.app z := by
  apply Pi.hom_ext
  intro k
  simpa only [countableProductPrefixComponentLift, countableProductPrefixProjection_f,
    Pi.finitePrefixProjection, Category.assoc, Iso.inv_hom_id_assoc,
    Pi.map'_comp_π, Category.comp_id, Pi.lift_comp_π] using
      countableProductPrefixConeCoordinate_eq K X χ b a hrow i s z k

/-- All finite prefixes uniquely determine the original degreewise map. -/
theorem countableProductPrefixComponentLift_uniq (i : I)
    (s : Cone (F ⋙ eval C c i)) (m : s.pt ⟶ K.X i)
    (hm : ∀ z : OrderDual ℤ, m ≫ (p (z : ℤ).toNat).f i = s.π.app z) :
    m = countableProductPrefixComponentLift K X χ b a hrow i s := by
  apply (cancel_mono (χ i).hom).1
  simp only [countableProductPrefixComponentLift, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  apply Pi.hom_ext
  intro n
  have h := congrArg
    (fun g : s.pt ⟶ ∏ᶜ (fun k : Fin (n + 1) => X i k.val) =>
      g ≫ Pi.π (fun k : Fin (n + 1) => X i k.val) (Fin.last n))
    (hm (Int.ofNat (n + 1) : OrderDual ℤ))
  simpa only [countableProductPrefixProjection_f, Pi.finitePrefixProjection,
    countableProductPrefixConeCoordinate, Category.assoc, Pi.map'_comp_π,
    Category.comp_id, Fin.val_last, Pi.lift_comp_π] using h

/-- In every degree, the original Nat product is the limit of its finite-prefix tower. -/
def countableProductPrefixCone_component_isLimit (i : I) :
    IsLimit ((eval C c i).mapCone (countableProductPrefixCone K X χ b a hrow)) where
  lift s := countableProductPrefixComponentLift K X χ b a hrow i s
  fac s z := by
    simpa only [Functor.mapCone_π_app, eval_map, countableProductPrefixCone,
      countableProductPrefixProjectionNatTrans] using
        countableProductPrefixComponentLift_fac K X χ b a hrow i s z
  uniq s m hm := by
    apply countableProductPrefixComponentLift_uniq K X χ b a hrow i s m
    intro z
    simpa only [Functor.mapCone_π_app, eval_map, countableProductPrefixCone,
      countableProductPrefixProjectionNatTrans] using hm z

/-- Native pointwise limit formation gives the limit in the category of actual complexes. -/
def countableProductPrefixConeIsLimit :
    IsLimit (countableProductPrefixCone K X χ b a hrow) :=
  isLimitOfEval F (countableProductPrefixCone K X χ b a hrow)
    (fun i => countableProductPrefixCone_component_isLimit K X χ b a hrow i)

/-- The actual prefix tower has a limit, supplied by the original complex. -/
instance countableProductPrefixFunctor_hasLimit : HasLimit F :=
  HasLimit.mk ⟨countableProductPrefixCone K X χ b a hrow,
    countableProductPrefixConeIsLimit K X χ b a hrow⟩

/-- The chosen categorical limit is canonically the original product complex. -/
def countableProductPrefixLimitIso : limit F ≅ K :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit F)
    (countableProductPrefixConeIsLimit K X χ b a hrow)

/-- The limit chart retains every original cochain prefix projection. -/
@[reassoc (attr := simp)]
theorem countableProductPrefixLimitIso_hom_projection (z : OrderDual ℤ) :
    (countableProductPrefixLimitIso K X χ b a hrow).hom ≫ p (z : ℤ).toNat =
      limit.π F z :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ z

/-- The original complex maps to the limit with exactly its original prefix maps. -/
@[reassoc (attr := simp)]
theorem countableProductPrefixLimitIso_inv_projection (z : OrderDual ℤ) :
    (countableProductPrefixLimitIso K X χ b a hrow).inv ≫ limit.π F z =
      p (z : ℤ).toNat :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ z

/-- The original cochain maps are uniquely determined by all their finite prefixes. -/
theorem countableProductPrefixProjection_jointly_monic {L : HomologicalComplex C c}
    (f g : L ⟶ K) (h : ∀ z : OrderDual ℤ, f ≫ p (z : ℤ).toNat = g ≫ p (z : ℤ).toNat) :
    f = g := by
  apply (countableProductPrefixConeIsLimit K X χ b a hrow).hom_ext
  intro z
  exact h z

end HomologicalComplex
