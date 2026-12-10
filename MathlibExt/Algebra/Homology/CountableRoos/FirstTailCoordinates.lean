/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CountableRoos.CharacteristicTwo

/-!
# Actual first-tail coordinates and the original tail inclusion

The first tail's two degree objects are products over the original
resolution coordinates `1 + m`. Their charts come from the native
product-tail fan. Under those charts, the actual inclusion has zero
insertion in degree zero and the identity in degree one. The actual first
tail differential is consequently the original Roos tail difference in
characteristic two. No infinity or filtration comparison is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open LinearMap.CountableRoos
open HomologicalComplex₂.CountableRoos

universe u v

namespace ModuleCat.CountableRoos.Realization

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]

abbrev firstTail (ρ : V →ₗ[k] V) := (K ρ).dualResolutionTail 1

def firstTailRowIso (ρ : V →ₗ[k] V) (a : Fin 2) (m : ℕ) :
    (K ρ).dualResolutionTailDegreeRowFamily 1 (a.val : ℤ) m ≅
      coefficient (k := k) (V := V) :=
  cellDegreeIso ρ a ((a.val : ℤ) - (1 + (m : ℤ))) (1 + (m : ℤ)) (by omega)
    (by have ha := a.isLt; omega)

def firstTailProjection (ρ : V →ₗ[k] V) (a : Fin 2) (m : ℕ) :
    (firstTail ρ).X (a.val : ℤ) ⟶ coefficient (k := k) (V := V) :=
  (K ρ).dualResolutionTailDegreeProjection 1 ((a.val : ℤ) - (1 + (m : ℤ)))
    (1 + (m : ℤ)) (a.val : ℤ) (by omega) ≫ (firstTailRowIso ρ a m).hom

def firstTailFan (ρ : V →ₗ[k] V) (a : Fin 2) :
    Fan (fun _ : ℕ => coefficient (k := k) (V := V)) :=
  Fan.mk ((firstTail ρ).X (a.val : ℤ)) (firstTailProjection ρ a)

def firstTailFanIsLimit (ρ : V →ₗ[k] V) (a : Fin 2) : IsLimit (firstTailFan ρ a) := by
  let L := (K ρ).dualResolutionTailDegreeFanIsLimit 1 (a.val : ℤ)
  let convert (s : Fan (fun _ : ℕ => coefficient (k := k) (V := V))) :=
    Fan.mk s.pt (fun m => s.π.app (Discrete.mk m) ≫ (firstTailRowIso ρ a m).inv)
  let lift (s : Fan (fun _ : ℕ => coefficient (k := k) (V := V))) := L.lift (convert s)
  refine { lift := lift, fac := ?_, uniq := ?_ }
  · intro s j
    rcases j with ⟨m⟩
    change (lift s ≫
      (K ρ).dualResolutionTailDegreeProjection 1 ((a.val : ℤ) - (1 + (m : ℤ)))
        (1 + (m : ℤ)) (a.val : ℤ) (by omega)) ≫ (firstTailRowIso ρ a m).hom = _
    rw [show lift s ≫
      (K ρ).dualResolutionTailDegreeProjection 1 ((a.val : ℤ) - (1 + (m : ℤ)))
        (1 + (m : ℤ)) (a.val : ℤ) (by omega) =
      s.π.app (Discrete.mk m) ≫ (firstTailRowIso ρ a m).inv from L.fac (convert s) (Discrete.mk m)]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro s g hg
    apply L.hom_ext
    intro j
    rcases j with ⟨m⟩
    rw [L.fac]
    have h := congrArg (fun f => f ≫ (firstTailRowIso ρ a m).inv) (hg (Discrete.mk m))
    simpa only [firstTailFan, firstTailProjection, convert, Category.assoc,
      Iso.hom_inv_id, Category.comp_id] using h

def firstTailDegreeIso (ρ : V →ₗ[k] V) (a : Fin 2) :
    (firstTail ρ).X (a.val : ℤ) ≅ ModuleCat.of k (Sequences V) :=
  (firstTailFanIsLimit ρ a).conePointUniqueUpToIso (sequenceFanIsLimit (k := k) (V := V))

@[reassoc]
theorem firstTailDegreeIso_hom_projection (ρ : V →ₗ[k] V) (a : Fin 2) (m : ℕ) :
    (firstTailDegreeIso ρ a).hom ≫ ModuleCat.ofHom (LinearMap.proj m) =
      firstTailProjection ρ a m :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk m)

@[reassoc]
theorem firstTailDegreeIso_inv_projection (ρ : V →ₗ[k] V) (a : Fin 2) (m : ℕ) :
    (firstTailDegreeIso ρ a).inv ≫ firstTailProjection ρ a m =
      ModuleCat.ofHom (LinearMap.proj m) :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ (Discrete.mk m)

/-- The actual first-tail inclusion is the identity on its original
degree-one product coordinates. -/
theorem firstTailInclusion_targetCoordinates (ρ : V →ₗ[k] V) :
    ((K ρ).dualResolutionTailInclusion 1).f 1 ≫ (degreeOneIso ρ).hom =
      (firstTailDegreeIso ρ (1 : Fin 2)).hom := by
  apply (sequenceFanIsLimit (k := k) (V := V)).hom_ext
  intro j
  rcases j with ⟨m⟩
  simp only [Category.assoc, degreeOneIso, degreeIso_hom_projection,
    firstTailDegreeIso_hom_projection, degreeProjection, firstTailProjection,
    actualTotalProjection_tailInclusion_assoc]
  have hi : (1 : ℤ) - (1 + (m : ℤ)) = -(m : ℤ) := by omega
  simp only [firstTailRowIso, hi]

/-- The actual source coordinate map inserts zero at resolution zero;
it is not replaced by the generic drop map. -/
theorem firstTailInclusion_sourceCoordinates (ρ : V →ₗ[k] V) :
    ((K ρ).dualResolutionTailInclusion 1).f 0 ≫ (degreeZeroIso ρ).hom =
      (firstTailDegreeIso ρ (0 : Fin 2)).hom ≫ ModuleCat.ofHom zeroInsert := by
  apply (sequenceFanIsLimit (k := k) (V := V)).hom_ext
  intro j
  rcases j with ⟨m⟩
  simp only [Category.assoc, degreeZeroIso, degreeIso_hom_projection]
  cases m with
  | zero =>
      unfold degreeProjection
      rw [actualTotalProjection_tailInclusion_assoc]
      rw [(K ρ).dualResolutionTailDegreeProjection_eq_zero 1 0 0 0 (by omega) (by omega)]
      ext a
      simp [zeroInsert_zero]
  | succ m =>
      have hdrop : ModuleCat.ofHom (zeroInsert (k := k) (V := V)) ≫
          ModuleCat.ofHom (LinearMap.proj (m + 1)) = ModuleCat.ofHom (LinearMap.proj m) := by
        ext a
        rfl
      rw [hdrop, firstTailDegreeIso_hom_projection]
      unfold degreeProjection firstTailProjection firstTailRowIso
      rw [actualTotalProjection_tailInclusion_assoc]
      simp only [Nat.cast_add, Nat.cast_one, zero_add, sub_eq_add_neg, add_comm, add_left_comm,
        add_assoc]

section CharacteristicTwo

variable [CharP k 2]

/-- The first-tail differential is obtained from the actual inclusion
chain map and the original product-total differential chart. -/
theorem firstTailDifferential_eq_roosTail (ρ : V →ₗ[k] V) :
    (firstTailDegreeIso ρ (0 : Fin 2)).inv ≫ (firstTail ρ).d 0 1 ≫
        (firstTailDegreeIso ρ (1 : Fin 2)).hom = ModuleCat.ofHom (tailDifference ρ) := by
  have hsource : (firstTailDegreeIso ρ (0 : Fin 2)).inv ≫
      ((K ρ).dualResolutionTailInclusion 1).f 0 =
    ModuleCat.ofHom zeroInsert ≫ (degreeZeroIso ρ).inv := by
    have h := congrArg
      (fun f => (firstTailDegreeIso ρ (0 : Fin 2)).inv ≫ f ≫ (degreeZeroIso ρ).inv)
      (firstTailInclusion_sourceCoordinates ρ)
    simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
      Category.comp_id] using h
  calc
    _ = (firstTailDegreeIso ρ (0 : Fin 2)).inv ≫ (firstTail ρ).d 0 1 ≫
        ((K ρ).dualResolutionTailInclusion 1).f 1 ≫ (degreeOneIso ρ).hom := by
      rw [firstTailInclusion_targetCoordinates]
    _ = (firstTailDegreeIso ρ (0 : Fin 2)).inv ≫
        ((K ρ).dualResolutionTailInclusion 1).f 0 ≫ (total ρ).d 0 1 ≫
          (degreeOneIso ρ).hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => (firstTailDegreeIso ρ (0 : Fin 2)).inv ≫ f ≫ (degreeOneIso ρ).hom)
        (((K ρ).dualResolutionTailInclusion 1).comm 0 1).symm
    _ = ModuleCat.ofHom zeroInsert ≫
        ((degreeZeroIso ρ).inv ≫ (total ρ).d 0 1 ≫ (degreeOneIso ρ).hom) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (total ρ).d 0 1 ≫ (degreeOneIso ρ).hom) hsource
    _ = ModuleCat.ofHom zeroInsert ≫ ModuleCat.ofHom (difference ρ) := by
      rw [originalDifferential_eq_roos]
    _ = ModuleCat.ofHom (tailDifference ρ) := ModuleCat.hom_ext (difference_zeroInsert ρ)

end CharacteristicTwo

end ModuleCat.CountableRoos.Realization
