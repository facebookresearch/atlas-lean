/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherInfinitesimals

/-!
# Order inclusions of infinitesimal loci

If `k ≤ l`, the order-`k` infinitesimals include into the order-`l` infinitesimals without
changing coordinates. For a single coordinate this uses monotonicity of vanishing powers in
a ring object. For tuples in a commutative ring object, every word of length `l+1` in the
coordinates has a prefix of length `k+1`, whose product already vanishes. This includes words
with repeated indices; when the arity is zero there are no such words.

These inclusions are monomorphisms, preserve identities and composition of order comparisons,
and agree under the single-coordinate isomorphism. The constructions use only the products
and equalizers defining the loci involved.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

namespace higherInfinitesimals

variable (R : C) [RingObj R] {k l m : ℕ}
  [HasEqualizer ((𝟙 R : R ⟶ R) ^ (k + 1)) (0 : R ⟶ R)]

section Target

variable [HasEqualizer ((𝟙 R : R ⟶ R) ^ (l + 1)) (0 : R ⟶ R)]

/-- For `k ≤ l`, the canonical map `D_k ⟶ D_l` is the lift of the coordinate of `D_k`
through the order-`l` equalizer. It needs only those two equalizers of the ring object `R`. -/
def orderInclusion (h : k ≤ l) : higherInfinitesimals R k ⟶ higherInfinitesimals R l :=
  lift R l (ι R k) (pow_eq_zero_of_le (Nat.succ_le_succ h) (by
    simpa only [Category.id_comp] using comp_ι_pow R k (𝟙 _)))

/-- The order inclusion preserves the coordinate in `R`. -/
@[reassoc (attr := simp)]
theorem orderInclusion_ι (h : k ≤ l) : orderInclusion R h ≫ ι R l = ι R k := by
  simp only [orderInclusion, lift_ι]

/-- The order inclusion `D_k ⟶ D_l` is monic. -/
instance (h : k ≤ l) : Mono (orderInclusion R h) :=
  mono_of_mono_fac (orderInclusion_ι R h)

/-- Composing scalar order inclusions agrees with the inclusion for the transitive inequality. -/
@[reassoc (attr := simp)]
theorem orderInclusion_comp [HasEqualizer ((𝟙 R : R ⟶ R) ^ (m + 1)) (0 : R ⟶ R)]
    (hkl : k ≤ l) (hlm : l ≤ m) :
    orderInclusion R hkl ≫ orderInclusion R hlm = orderInclusion R (hkl.trans hlm) :=
  (cancel_mono (ι R m)).mp (by simp)

end Target

/-- The order inclusion at the same scalar order is the identity. -/
@[simp]
theorem orderInclusion_refl : orderInclusion R (le_refl k) = 𝟙 (higherInfinitesimals R k) :=
  (cancel_mono (ι R k)).mp (by simp)

end higherInfinitesimals

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

namespace higherInfinitesimalsTuple

variable (R : C) [CommRingObj R] (n : ℕ) {k l m : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]

section Target

variable [HasProduct (fun _ : Fin (l + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,l,n]]

/-- For `k ≤ l`, the canonical map `D_k(n) ⟶ D_l(n)` lifts the unchanged tuple of coordinates.
In each length-`l+1` word, the product of its first `k+1` coordinates already vanishes. The
only products and equalizers required are those defining the source and target loci. -/
def orderInclusion (h : k ≤ l) :
    higherInfinitesimalsTuple R k n ⟶ higherInfinitesimalsTuple R l n :=
  lift R l n (coord R k n) (fun word ↦ by
    obtain ⟨extra, hlen⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ h)
    let relabel := finCongr hlen
    let word' : Fin (k + 1 + extra) → Fin n := word ∘ relabel.symm
    have hreindex : (∏ index, coord R k n (word index)) =
        ∏ index, coord R k n (word' index) :=
      Fintype.prod_equiv relabel _ _ (fun index ↦ by simp [word'])
    rw [hreindex, Fin.prod_univ_add]
    have hprefix := prod_coord R k n (𝟙 _) (fun index ↦ word' (Fin.castAdd extra index))
    simp only [Category.id_comp] at hprefix
    rw [hprefix, zero_mul])

/-- The tuple order inclusion preserves each coordinate in `R`. -/
@[reassoc (attr := simp)]
theorem orderInclusion_coord (h : k ≤ l) (i : Fin n) :
    orderInclusion R n h ≫ coord R l n i = coord R k n i := by
  simp only [orderInclusion, lift_coord]

/-- The order inclusion `D_k(n) ⟶ D_l(n)` is monic because its coordinates determine the input. -/
instance (h : k ≤ l) : Mono (orderInclusion R n h) where
  right_cancellation x y heq := hom_ext R k n (fun i ↦ by
    simpa only [Category.assoc, orderInclusion_coord] using heq =≫ coord R l n i)

/-- Composing tuple order inclusions agrees with the inclusion for the transitive inequality. -/
@[reassoc (attr := simp)]
theorem orderInclusion_comp [HasProduct (fun _ : Fin (m + 1) → Fin n ↦ R)]
    [HasTupleEqualizer[R,m,n]] (hkl : k ≤ l) (hlm : l ≤ m) :
    orderInclusion R n hkl ≫ orderInclusion R n hlm = orderInclusion R n (hkl.trans hlm) :=
  hom_ext R m n (fun i ↦ by simp)

end Target

/-- The order inclusion at the same tuple order is the identity. -/
@[simp]
theorem orderInclusion_refl :
    orderInclusion R n (le_refl k) = 𝟙 (higherInfinitesimalsTuple R k n) :=
  hom_ext R k n (fun i ↦ by simp)

end higherInfinitesimalsTuple

namespace higherInfinitesimalsTuple

variable (R : C) [CommRingObj R] {k l : ℕ} [HasProduct (fun _ : Fin 1 ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin 1 ↦ R)] [HasTupleEqualizer[R,k,1]]
  [HasProduct (fun _ : Fin (l + 1) → Fin 1 ↦ R)] [HasTupleEqualizer[R,l,1]]
  [HasEqualizer ((𝟙 R : R ⟶ R) ^ (k + 1)) (0 : R ⟶ R)]
  [HasEqualizer ((𝟙 R : R ⟶ R) ^ (l + 1)) (0 : R ⟶ R)]

/-- At arity one the tuple and scalar order inclusions agree under the respective
single-coordinate isomorphisms. -/
@[reassoc]
theorem orderInclusion_arityOneIso_hom (h : k ≤ l) :
    orderInclusion R 1 h ≫ (arityOneIso R l).hom =
      (arityOneIso R k).hom ≫ higherInfinitesimals.orderInclusion R h :=
  (cancel_mono (higherInfinitesimals.ι R l)).mp (by simp)

end higherInfinitesimalsTuple

end CategoryTheory
