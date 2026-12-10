/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveCocycleNaturality

/-!
# Resolution tails and the integer sign in projective Ext products

A signed tail from degree a of P to Q gives an actual degree-a cocycle
on their integer cochain extensions. Composing with a degree-b cocycle
to a coefficient object reads the bth tail component.

An ordinary chain tail is converted to a signed tail by multiplying its
bth component by (-1)^(a*b). The product formula therefore carries that
integer sign. The construction and formula are universal in an abelian
category, independently of the characteristic of any coefficient ring.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Preadditive CochainComplex HomComplex Abelian

universe w v u

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (a : ℕ)

/-- Actual signed chain components from the ath tail of P to Q. -/
structure SignedTail where
  /-- The component from degree a+b to degree b. -/
  map (b : ℕ) : P.complex.X (a + b) ⟶ Q.complex.X b
  /-- The signed chain relation for a degree-a Hom-complex cocycle. -/
  comm (b : ℕ) : map (b + 1) ≫ Q.complex.d (b + 1) b =
    (a : ℤ).negOnePow • (P.complex.d (a + b + 1) (a + b) ≫ map b)

/-- Ordinary chain-tail components, prior to the Hom-complex sign conversion. -/
structure UnsignedTail where
  /-- The original component, with no scalar sign in its definition. -/
  map (b : ℕ) : P.complex.X (a + b) ⟶ Q.complex.X b
  /-- The ordinary chain relation on the shifted tail. -/
  comm (b : ℕ) : map (b + 1) ≫ Q.complex.d (b + 1) b =
    P.complex.d (a + b + 1) (a + b) ≫ map b

namespace UnsignedTail

variable {P Q a}

/-- The native integer sign converts an ordinary tail into an actual signed tail. -/
def signed (t : P.UnsignedTail Q a) : P.SignedTail Q a where
  map b := ((a : ℤ) * b).negOnePow • t.map b
  comm b := by
    rw [Linear.units_smul_comp, t.comm, Linear.comp_units_smul, smul_smul]
    have hs : ((a : ℤ) * (b + 1 : ℕ)).negOnePow =
        (a : ℤ).negOnePow * ((a : ℤ) * b).negOnePow := by
      rw [show ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 by omega,
        mul_add, mul_one, Int.negOnePow_add, mul_comm]
    rw [hs]

/-- Every component of the converted tail retains the universal integer formula. -/
@[simp]
theorem signed_map (t : P.UnsignedTail Q a) (b : ℕ) :
    t.signed.map b = ((a : ℤ) * b).negOnePow • t.map b := rfl

/-- The augmentation component has no sign. -/
@[simp]
theorem signed_map_zero (t : P.UnsignedTail Q a) : t.signed.map 0 = t.map 0 := by
  simp only [signed_map, Nat.cast_zero, mul_zero, Int.negOnePow_zero, one_smul]

/-- The degree-one tail has a genuinely negative odd component. -/
theorem signed_one_map_one (t : P.UnsignedTail Q 1) : t.signed.map 1 = -t.map 1 := by
  simp only [signed_map, Nat.cast_one, mul_one, Int.negOnePow_one, Units.neg_smul, one_smul]

end UnsignedTail

namespace SignedTail

variable {P Q a}

/-- Extend the actual signed tail by zero at positive target degrees. -/
def toCochain (t : P.SignedTail Q a) : Cochain P.cochainComplex Q.cochainComplex (a : ℤ) :=
  Cochain.mk fun p q hpq =>
    if hq : q ≤ 0 then
      (P.cochainComplexXIso p (a + (-q).toNat) (by omega)).hom ≫
        t.map (-q).toNat ≫ (Q.cochainComplexXIso q (-q).toNat (by omega)).inv
    else 0

/-- The component at the actual negative degrees is the original signed tail component. -/
theorem toCochain_v (t : P.SignedTail Q a) (b : ℕ) :
    t.toCochain.v (-((a + b : ℕ) : ℤ)) (-(b : ℤ)) (by omega) =
      (P.cochainComplexXIso (-((a + b : ℕ) : ℤ)) (a + b) rfl).hom ≫
        t.map b ≫ (Q.cochainComplexXIso (-(b : ℤ)) b rfl).inv := by
  simp [toCochain]

/-- The signed chain relation is exactly the native Hom-complex cocycle equation. -/
theorem toCochain_closed (t : P.SignedTail Q a) : δ (a : ℤ) ((a : ℤ) + 1) t.toCochain = 0 := by
  apply Cochain.ext
  intro p q hpq
  by_cases hq : q ≤ 0
  · obtain ⟨b, rfl⟩ := Int.exists_eq_neg_ofNat hq
    have hp : p = -((a + b + 1 : ℕ) : ℤ) := by omega
    subst p
    rw [δ_v (a : ℤ) ((a : ℤ) + 1) rfl t.toCochain _ _ hpq
      (-((b + 1 : ℕ) : ℤ)) (-((a + b : ℕ) : ℤ)) (by omega) (by omega),
      Cochain.zero_v, toCochain_v, toCochain_v,
      Q.cochainComplex_d _ _ (b + 1) b rfl rfl,
      P.cochainComplex_d _ _ (a + b + 1) (a + b) rfl rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
    have hs : t.map (b + 1) ≫ Q.complex.d (b + 1) b +
        ((a : ℤ) + 1).negOnePow •
          (P.complex.d (a + b + 1) (a + b) ≫ t.map b) = 0 := by
      rw [t.comm, Int.negOnePow_succ, Units.neg_smul]
      exact add_neg_cancel _
    have hc := congrArg (fun f : P.complex.X (a + b + 1) ⟶ Q.complex.X b =>
      (P.cochainComplexXIso _ _ rfl).hom ≫ f ≫
        (Q.cochainComplexXIso _ _ rfl).inv) hs
    simpa only [comp_add, add_comp, Linear.comp_units_smul, Linear.units_smul_comp,
      Category.assoc, comp_zero, zero_comp] using hc
  · exact (CochainComplex.isZero_of_isStrictlyLE Q.cochainComplex 0 q
      (by omega)).eq_of_tgt _ _

/-- The actual positive-degree cocycle supplied by the signed resolution tail. -/
def toCocycle (t : P.SignedTail Q a) : Cocycle P.cochainComplex Q.cochainComplex (a : ℤ) :=
  Cocycle.mk t.toCochain ((a : ℤ) + 1) rfl t.toCochain_closed

/-- The original components are retained by the actual cocycle constructor. -/
theorem toCocycle_v (t : P.SignedTail Q a) (b : ℕ) :
    t.toCocycle.val.v (-((a + b : ℕ) : ℤ)) (-(b : ℤ)) (by omega) =
      (P.cochainComplexXIso (-((a + b : ℕ) : ℤ)) (a + b) rfl).hom ≫
        t.map b ≫ (Q.cochainComplexXIso (-(b : ℤ)) b rfl).inv := t.toCochain_v b

/-- Composing a signed component with a closed coefficient map gives a closed product map. -/
theorem map_comp_closed (t : P.SignedTail Q a) {b : ℕ} (g : Q.complex.X b ⟶ Z)
    (hg : Q.complex.d (b + 1) b ≫ g = 0) :
    P.complex.d (a + b + 1) (a + b) ≫ t.map b ≫ g = 0 := by
  have h := congrArg (fun f : P.complex.X (a + b + 1) ⟶ Q.complex.X b => f ≫ g)
    (t.comm b)
  have hz : (a : ℤ).negOnePow •
      (P.complex.d (a + b + 1) (a + b) ≫ t.map b ≫ g) = 0 := by
    simpa only [Category.assoc, hg, comp_zero, Linear.units_smul_comp] using h.symm
  have hh := congrArg (fun f : P.complex.X (a + b + 1) ⟶ Z => (a : ℤ).negOnePow • f) hz
  simpa only [smul_smul, Int.units_mul_self, one_smul, smul_zero] using hh

private def singleCocycle (Q : ProjectiveResolution Y) {b : ℕ} (g : Q.complex.X b ⟶ Z)
    (hg : Q.complex.d (b + 1) b ≫ g = 0) :
    Cocycle Q.cochainComplex ((singleFunctor C 0).obj Z) (b : ℤ) :=
  Cocycle.toSingleMk ((Q.cochainComplexXIso (-b) b rfl).hom ≫ g)
    (by simp) (-(b + 1)) (by omega)
    (by simp [Q.cochainComplex_d _ _ _ _ rfl rfl, Category.assoc, hg])

/-- Native cocycle composition reads the actual bth signed tail component. -/
private theorem comp_singleCocycle (t : P.SignedTail Q a) {b : ℕ}
    (g : Q.complex.X b ⟶ Z) (hg : Q.complex.d (b + 1) b ≫ g = 0) :
    t.toCocycle.comp (singleCocycle Q g hg) (by omega) =
      singleCocycle P (t.map b ≫ g) (t.map_comp_closed g hg) := by
  apply Cocycle.ext
  apply (Cochain.toSingleEquiv (p := -((a + b : ℕ) : ℤ))
    (q := 0) (n := ((a + b : ℕ) : ℤ)) (by omega)).injective
  change (t.toCocycle.val.comp (singleCocycle Q g hg).val (by omega)).v _ 0 (by omega) ≫ _ = _
  rw [Cochain.comp_v t.toCocycle.val (singleCocycle Q g hg).val (by omega)
    (-((a + b : ℕ) : ℤ)) (-(b : ℤ)) 0 (by omega) (by omega), toCocycle_v]
  simp only [singleCocycle, Cocycle.toSingleMk_coe, Cochain.toSingleMk_v,
    Cochain.toSingleEquiv_toSingleMk, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem ofHom_π'_eq_singleCocycle :
    Cocycle.ofHom Q.π' = singleCocycle Q (Q.π.f 0) Q.complex_d_comp_π_f_zero := by
  apply Cocycle.ext
  apply (Cochain.toSingleEquiv (p := 0) (q := 0) (n := 0) rfl).injective
  simp only [Cochain.toSingleEquiv_apply, Cocycle.ofHom_coe, Cochain.ofHom_v,
    Q.π'_f_zero, singleCocycle, Cocycle.toSingleMk_coe,
    Cochain.toSingleEquiv_toSingleMk, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The original augmentation component represents the Ext class of the signed tail. -/
theorem fromCocycle_postcomp_π' [HasExt.{w} C] (t : P.SignedTail Q a) :
    P.fromCocycle (t.toCocycle.postcomp Q.π') =
      P.extMk (t.map 0 ≫ Q.π.f 0) (a + 1) rfl
        (t.map_comp_closed (Q.π.f 0) Q.complex_d_comp_π_f_zero) := by
  change P.fromCocycle (t.toCocycle.comp (Cocycle.ofHom Q.π') (add_zero (a : ℤ))) = _
  rw [ofHom_π'_eq_singleCocycle, comp_singleCocycle]
  exact P.fromCocycle_toSingleMk _ _

/-- A signed tail is an actual lift of its augmented cocycle. -/
def cocycleLift (t : P.SignedTail Q a) :
    P.CocycleLift Q (t.toCocycle.postcomp Q.π') where
  cocycle := t.toCocycle
  augmentation_class := rfl

/-- The actual tail-product computation agrees with the native Ext product in every degree. -/
theorem extMk_comp [HasExt.{w} C] (t : P.SignedTail Q a) {b : ℕ}
    (g : Q.complex.X b ⟶ Z) (hg : Q.complex.d (b + 1) b ≫ g = 0) :
    (P.extMk (t.map 0 ≫ Q.π.f 0) (a + 1) rfl
      (t.map_comp_closed (Q.π.f 0) Q.complex_d_comp_π_f_zero)).comp
        (Q.extMk g (b + 1) rfl hg) rfl =
      P.extMk (t.map b ≫ g) (a + b + 1) rfl (t.map_comp_closed g hg) := by
  have h := P.productOfLift_eq_comp Q t.cocycleLift (singleCocycle Q g hg) rfl
  rw [productOfLift, productCocycleOfLift, comp_singleCocycle] at h
  rw [fromCocycle_postcomp_π', P.fromCocycle_toSingleMk, Q.fromCocycle_toSingleMk] at h
  exact h.symm

end SignedTail

namespace UnsignedTail

variable {P Q a}

/-- The augmentation component of an ordinary tail is a genuine cocycle. -/
theorem augmentation_closed (t : P.UnsignedTail Q a) :
    P.complex.d (a + 1) a ≫ t.map 0 ≫ Q.π.f 0 = 0 := by
  simpa only [signed_map_zero] using
    t.signed.map_comp_closed (Q.π.f 0) Q.complex_d_comp_π_f_zero

/-- The native Yoneda product for an ordinary chain tail has the universal integer
factor (-1)^(a*b). -/
theorem extMk_comp_integer_sign [HasExt.{w} C] (t : P.UnsignedTail Q a) {b : ℕ}
    (g : Q.complex.X b ⟶ Z) (hg : Q.complex.d (b + 1) b ≫ g = 0) :
    (P.extMk (t.map 0 ≫ Q.π.f 0) (a + 1) rfl t.augmentation_closed).comp
      (Q.extMk g (b + 1) rfl hg) rfl =
    ((a : ℤ) * b).negOnePow •
      P.extMk (t.map b ≫ g) (a + b + 1) rfl (by
        rw [← Category.assoc, ← t.comm, Category.assoc, hg, comp_zero]) := by
  have h := t.signed.extMk_comp g hg
  rw [signed_map_zero, signed_map, Linear.units_smul_comp] at h
  have hs := P.smul_extMk (((a : ℤ) * b).negOnePow : ℤ)
    (t.map b ≫ g) (a + b + 1) rfl
    (by rw [← Category.assoc, ← t.comm, Category.assoc, hg, comp_zero])
  change _ = ((a : ℤ) * b).negOnePow • _
  exact h.trans hs.symm

/-- The odd-odd product has a genuinely negative coefficient before any characteristic reduction. -/
theorem extMk_comp_one_one [HasExt.{w} C] (t : P.UnsignedTail Q 1)
    (g : Q.complex.X 1 ⟶ Z) (hg : Q.complex.d 2 1 ≫ g = 0) :
    (P.extMk (t.map 0 ≫ Q.π.f 0) 2 rfl t.augmentation_closed).comp
      (Q.extMk g 2 rfl hg) rfl =
      -P.extMk (t.map 1 ≫ g) 3 rfl
        (by rw [← Category.assoc, ← t.comm, Category.assoc, hg, comp_zero]) := by
  simpa only [Nat.cast_one, mul_one, Int.negOnePow_one, Units.neg_smul, one_smul] using
    t.extMk_comp_integer_sign g hg

end UnsignedTail

end CategoryTheory.ProjectiveResolution
