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

public import MathlibExt.Algebra.Homology.CountableRoos.HomologyCoordinates

/-!
# Coordinates of the actual finite product-tail quotients

The finite coordinate charts are obtained from the native finite-quotient
product fan. The actual quotient projection retains the original finite
prefix. Its chain-map equation then computes the finite quotient's actual
differential as the original finite Roos matrix. No finite quotient complex
comparison is assumed as an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open LinearMap.CountableRoos

universe u v

namespace ModuleCat.CountableRoos.Realization

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]

abbrev actualFiniteQuotient (ρ : V →ₗ[k] V) (n : ℕ) :=
  (K ρ).dualResolutionFiniteTailQuotient 1 ((n + 1 : ℕ) : ℤ) (by omega)

def actualFiniteProjection (ρ : V →ₗ[k] V) (n : ℕ) :
    firstTail ρ ⟶ actualFiniteQuotient ρ n :=
  cokernel.π ((K ρ).dualResolutionTailMap 1 (1 + ((n + 1 : ℕ) : ℤ)) (by omega))

def finiteRowIso (ρ : V →ₗ[k] V) (a : Fin 2) (n m : ℕ) (hm : m < n + 1) :
    (K ρ).dualResolutionFiniteQuotientDegreeRowFamily 1 (a.val : ℤ) (n + 1) m ≅
      coefficient (k := k) (V := V) :=
  eqToIso (by simp only [HomologicalComplex₂.dualResolutionFiniteQuotientDegreeRowFamily,
    dif_pos hm]) ≪≫ firstTailRowIso ρ a m

def actualFiniteDegreeFan (ρ : V →ₗ[k] V) (a : Fin 2) (n : ℕ) :
    Fan (fun _ : Fin (n + 1) => coefficient (k := k) (V := V)) :=
  Fan.mk ((actualFiniteQuotient ρ n).X (a.val : ℤ)) (fun i =>
    ((K ρ).dualResolutionFiniteQuotientDegreeFan 1 (a.val : ℤ) (n + 1)).π.app
      (Discrete.mk i.val) ≫ (finiteRowIso ρ a n i.val i.isLt).hom)

def actualFiniteDegreeFanIsLimit (ρ : V →ₗ[k] V) (a : Fin 2) (n : ℕ) :
    IsLimit (actualFiniteDegreeFan ρ a n) := by
  let L := (K ρ).dualResolutionFiniteQuotientDegreeFanIsLimit 1 (a.val : ℤ) (n + 1)
  let convert (s : Fan (fun _ : Fin (n + 1) => coefficient (k := k) (V := V))) :=
    Fan.mk s.pt (fun m => if hm : m < n + 1 then
      s.π.app (Discrete.mk (⟨m, hm⟩ : Fin (n + 1))) ≫ (finiteRowIso ρ a n m hm).inv else 0)
  let lift (s : Fan (fun _ : Fin (n + 1) => coefficient (k := k) (V := V))) :=
    L.lift (convert s)
  refine { lift := lift, fac := ?_, uniq := ?_ }
  · intro s j
    rcases j with ⟨i⟩
    change (lift s ≫
      ((K ρ).dualResolutionFiniteQuotientDegreeFan 1 (a.val : ℤ) (n + 1)).π.app
        (Discrete.mk i.val)) ≫ (finiteRowIso ρ a n i.val i.isLt).hom = _
    rw [show lift s ≫
      ((K ρ).dualResolutionFiniteQuotientDegreeFan 1 (a.val : ℤ) (n + 1)).π.app
        (Discrete.mk i.val) = (convert s).π.app (Discrete.mk i.val) from
      L.fac (convert s) (Discrete.mk i.val)]
    simp only [convert, dif_pos i.isLt, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro s g hg
    apply L.hom_ext
    intro j
    rcases j with ⟨m⟩
    by_cases hm : m < n + 1
    · rw [L.fac]
      have h := congrArg (fun f => f ≫ (finiteRowIso ρ a n m hm).inv)
        (hg (Discrete.mk (⟨m, hm⟩ : Fin (n + 1))))
      simpa only [actualFiniteDegreeFan, convert, dif_pos hm, Category.assoc,
        Iso.hom_inv_id, Category.comp_id] using h
    · have hz : IsZero ((K ρ).dualResolutionFiniteQuotientDegreeRowFamily
          1 (a.val : ℤ) (n + 1) m) := by
        simpa only [HomologicalComplex₂.dualResolutionFiniteQuotientDegreeRowFamily,
          dif_neg hm] using isZero_zero (ModuleCat k)
      exact hz.eq_of_tgt _ _

def finiteSequenceFan (n : ℕ) :
    Fan (fun _ : Fin (n + 1) => coefficient (k := k) (V := V)) :=
  Fan.mk (ModuleCat.of k (FiniteSequences V n)) (fun i => ModuleCat.ofHom (LinearMap.proj i))

def finiteSequenceFanIsLimit (n : ℕ) : IsLimit (finiteSequenceFan (k := k) (V := V) n) where
  lift s := ModuleCat.ofHom (LinearMap.pi (fun i => (s.π.app (Discrete.mk i)).hom))
  fac s j := by rcases j with ⟨i⟩; ext x; rfl
  uniq s g hg := by ext x i; exact congrArg (fun f => f x) (hg (Discrete.mk i))

def actualFiniteDegreeIso (ρ : V →ₗ[k] V) (a : Fin 2) (n : ℕ) :
    (actualFiniteQuotient ρ n).X (a.val : ℤ) ≅ ModuleCat.of k (FiniteSequences V n) :=
  (actualFiniteDegreeFanIsLimit ρ a n).conePointUniqueUpToIso
    (finiteSequenceFanIsLimit (k := k) (V := V) n)

@[reassoc]
theorem actualFiniteDegreeIso_hom_projection (ρ : V →ₗ[k] V) (a : Fin 2) (n : ℕ)
    (i : Fin (n + 1)) :
    (actualFiniteDegreeIso ρ a n).hom ≫ ModuleCat.ofHom (LinearMap.proj i) =
      ((K ρ).dualResolutionFiniteQuotientDegreeFan 1 (a.val : ℤ) (n + 1)).π.app
        (Discrete.mk i.val) ≫ (finiteRowIso ρ a n i.val i.isLt).hom :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk i)

/-- This is the original quotient projection, with its actual finite
prefix retained in both degree charts. -/
@[reassoc]
theorem actualFiniteProjection_coordinates (ρ : V →ₗ[k] V) (a : Fin 2) (n : ℕ) :
    (actualFiniteProjection ρ n).f (a.val : ℤ) ≫ (actualFiniteDegreeIso ρ a n).hom =
      (firstTailDegreeIso ρ a).hom ≫ ModuleCat.ofHom (prefix n) := by
  apply (finiteSequenceFanIsLimit (k := k) (V := V) n).hom_ext
  intro j
  rcases j with ⟨i⟩
  have hp : ModuleCat.ofHom (prefix (k := k) (V := V) n) ≫
      ModuleCat.ofHom (LinearMap.proj i) = ModuleCat.ofHom (LinearMap.proj i.val) := by
    ext x
    rfl
  simp only [Category.assoc, actualFiniteDegreeIso_hom_projection, hp,
    firstTailDegreeIso_hom_projection]
  simp only [actualFiniteProjection, HomologicalComplex₂.dualResolutionFiniteQuotientDegreeFan,
    dif_pos i.isLt, finiteRowIso, Iso.trans_hom, eqToIso.hom, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id,
    HomologicalComplex₂.dualResolutionFiniteQuotientDegreeProjection_π_assoc,
    firstTailProjection]

theorem actualFinite_degree_isZero (ρ : V →ₗ[k] V) (n : ℕ) (d : ℤ)
    (h₀ : d ≠ 0) (h₁ : d ≠ 1) : IsZero ((actualFiniteQuotient ρ n).X d) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ((K ρ).dualResolutionFiniteQuotientDegreeFanIsLimit 1 d (n + 1)).hom_ext
  intro j
  rcases j with ⟨m⟩
  have hz : IsZero ((K ρ).dualResolutionFiniteQuotientDegreeRowFamily 1 d (n + 1) m) := by
    by_cases hm : m < n + 1
    · have hX : IsZero ((K ρ).dualResolutionTailDegreeRowFamily 1 d m) :=
        (model_isZero_of_total_ne (coefficient (k := k) (V := V)) 0 (ModuleCat.ofHom ρ)
          none (d - (1 + (m : ℤ))) (1 + (m : ℤ)) (by omega) (by omega)).unop
      simpa only [HomologicalComplex₂.dualResolutionFiniteQuotientDegreeRowFamily,
        dif_pos hm] using hX
    · simpa only [HomologicalComplex₂.dualResolutionFiniteQuotientDegreeRowFamily,
        dif_neg hm] using isZero_zero (ModuleCat k)
  exact hz.eq_of_tgt _ _

section CharacteristicTwo

variable [CharP k 2]

/-- The finite quotient matrix is computed by the original quotient
chain map and original finite-prefix coordinates. -/
theorem actualFiniteDifferential_square (ρ : V →ₗ[k] V) (n : ℕ) :
    (actualFiniteQuotient ρ n).d 0 1 ≫ (actualFiniteDegreeIso ρ (1 : Fin 2) n).hom =
      (actualFiniteDegreeIso ρ (0 : Fin 2) n).hom ≫ ModuleCat.ofHom (finiteDifference ρ n) := by
  let c := CokernelCofork.ofπ
    (cokernel.π ((K ρ).dualResolutionTailMap 1 (1 + ((n + 1 : ℕ) : ℤ)) (by omega)))
    (cokernel.condition _)
  let hc := CokernelCofork.mapIsColimit c (cokernelIsCokernel _)
    (HomologicalComplex.eval (ModuleCat k) (.up ℤ) 0)
  letI : Epi ((actualFiniteProjection ρ n).f 0) := Cofork.IsColimit.epi hc
  apply (cancel_epi ((actualFiniteProjection ρ n).f 0)).1
  calc
    _ = (firstTail ρ).d 0 1 ≫ (actualFiniteProjection ρ n).f 1 ≫
        (actualFiniteDegreeIso ρ (1 : Fin 2) n).hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (actualFiniteDegreeIso ρ (1 : Fin 2) n).hom)
        ((actualFiniteProjection ρ n).comm 0 1)
    _ = (firstTail ρ).d 0 1 ≫
        ((firstTailDegreeIso ρ (1 : Fin 2)).hom ≫ ModuleCat.ofHom (prefix n)) := by
      rw [actualFiniteProjection_coordinates ρ (1 : Fin 2) n]
    _ = ((firstTailDegreeIso ρ (0 : Fin 2)).hom ≫ ModuleCat.ofHom (prefix n)) ≫
        ModuleCat.ofHom (finiteDifference ρ n) := firstTail_prefix_square ρ n
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ ModuleCat.ofHom (finiteDifference ρ n))
        (actualFiniteProjection_coordinates ρ (0 : Fin 2) n).symm

def actualFiniteToMatrixCokernelIso (ρ : V →ₗ[k] V) (n : ℕ) :
    cokernel ((actualFiniteQuotient ρ n).d 0 1) ≅
      cokernel (ModuleCat.ofHom (finiteDifference ρ n)) :=
  cokernel.mapIso _ _ (actualFiniteDegreeIso ρ (0 : Fin 2) n)
    (actualFiniteDegreeIso ρ (1 : Fin 2) n) (actualFiniteDifferential_square ρ n)

def actualFiniteCokernelIso (ρ : V →ₗ[k] V) (n : ℕ) :
    cokernel ((actualFiniteQuotient ρ n).d 0 1) ≅ ModuleCat.of k (FiniteQuotient ρ n) :=
  actualFiniteToMatrixCokernelIso ρ n ≪≫ finiteCokernelIso ρ n

@[reassoc]
theorem actualFiniteCokernelIso_projection (ρ : V →ₗ[k] V) (n : ℕ) :
    cokernel.π ((actualFiniteQuotient ρ n).d 0 1) ≫ (actualFiniteCokernelIso ρ n).hom =
      (actualFiniteDegreeIso ρ (1 : Fin 2) n).hom ≫
        ModuleCat.ofHom (finiteQuotientProjection ρ n) := by
  simp only [actualFiniteCokernelIso, actualFiniteToMatrixCokernelIso, Iso.trans_hom,
    cokernel.mapIso, cokernel.map, Category.assoc, cokernel.π_desc_assoc,
    finiteCokernelIso_projection]

/-- This map is induced by the original native quotient of product-tail
complexes, through its actual degree-zero and degree-one components. -/
def actualFiniteDifferentialCokernelProjection (ρ : V →ₗ[k] V) (n : ℕ) :
    cokernel ((firstTail ρ).d 0 1) ⟶ cokernel ((actualFiniteQuotient ρ n).d 0 1) :=
  cokernel.map _ _ ((actualFiniteProjection ρ n).f 0) ((actualFiniteProjection ρ n).f 1)
    ((actualFiniteProjection ρ n).comm 0 1).symm

/-- The physical finite-tail quotient map matches the original finite
Roos projection, with both actual differential-cokernel charts retained. -/
@[reassoc]
theorem actualFiniteDifferentialCokernelProjection_chart (ρ : V →ₗ[k] V) (n : ℕ) :
    actualFiniteDifferentialCokernelProjection ρ n ≫ (actualFiniteCokernelIso ρ n).hom =
      (firstTailCokernelIso ρ).hom ≫ ModuleCat.ofHom (finiteProjection ρ n) := by
  apply (cancel_epi (cokernel.π ((firstTail ρ).d 0 1))).1
  simp only [actualFiniteDifferentialCokernelProjection, cokernel.map, Category.assoc,
    cokernel.π_desc_assoc, actualFiniteCokernelIso_projection,
    firstTailCokernelIso_projection_assoc]
  rw [← Category.assoc, actualFiniteProjection_coordinates]
  simp only [Category.assoc]
  ext x
  exact finiteQuotientProjection_prefix ρ n ((firstTailDegreeIso ρ (1 : Fin 2)).hom x)

private theorem actualFinite_sc_one_g_zero (ρ : V →ₗ[k] V) (n : ℕ) :
    ((actualFiniteQuotient ρ n).sc 1).g = 0 := by
  have h₂ := actualFinite_degree_isZero ρ n 2 (by omega) (by omega)
  change (actualFiniteQuotient ρ n).dFrom 1 = 0
  rw [(actualFiniteQuotient ρ n).dFrom_eq
    (show (.up ℤ).Rel 1 2 by change (1 : ℤ) + 1 = 2; omega), h₂.eq_of_tgt _ 0, zero_comp]

private def actualFiniteOneCokernelIso (ρ : V →ₗ[k] V) (n : ℕ) :
    cokernel ((actualFiniteQuotient ρ n).dTo 1) ≅ cokernel ((actualFiniteQuotient ρ n).d 0 1) :=
  cokernel.mapIso _ _
    ((actualFiniteQuotient ρ n).xPrevIso
      (show (.up ℤ).Rel 0 1 by change (0 : ℤ) + 1 = 1; omega)) (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using
      (actualFiniteQuotient ρ n).dTo_eq
        (show (.up ℤ).Rel 0 1 by change (0 : ℤ) + 1 = 1; omega))

/-- These are the actual finite product-tail quotient cohomology objects,
with their original finite-matrix cokernel charts. -/
def actualFiniteHomologyOneIso (ρ : V →ₗ[k] V) (n : ℕ) :
    (actualFiniteQuotient ρ n).homology 1 ≅ ModuleCat.of k (FiniteQuotient ρ n) :=
  (actualFiniteQuotient ρ n).homologyIsoCokernelOfZeroOutgoing 0 1
    (by change (0 : ℤ) + 1 = 1; omega) (actualFinite_sc_one_g_zero ρ n) ≪≫
      actualFiniteCokernelIso ρ n

@[reassoc]
theorem actualFiniteHomologyOneIso_projection (ρ : V →ₗ[k] V) (n : ℕ) :
    (actualFiniteQuotient ρ n).homologyπ 1 ≫ (actualFiniteHomologyOneIso ρ n).hom =
      (actualFiniteQuotient ρ n).iCycles 1 ≫ (actualFiniteDegreeIso ρ (1 : Fin 2) n).hom ≫
        ModuleCat.ofHom (finiteQuotientProjection ρ n) := by
  rw [actualFiniteHomologyOneIso, Iso.trans_hom, ← Category.assoc,
    HomologicalComplex.homologyIsoCokernelOfZeroOutgoing_projection,
    Category.assoc, actualFiniteCokernelIso_projection]

/-- This is naturality of the actual native H¹ quotient-cone map, proved
through its original differential-cokernel chart and cycle-class projection. -/
@[reassoc]
theorem actualFiniteHomologyOneIso_naturality (ρ : V →ₗ[k] V) (n : ℕ) :
    HomologicalComplex.homologyMap (actualFiniteProjection ρ n) 1 ≫
        (actualFiniteHomologyOneIso ρ n).hom =
      (firstTailHomologyOneIso ρ).hom ≫ ModuleCat.ofHom (finiteProjection ρ n) := by
  simp only [actualFiniteHomologyOneIso, firstTailHomologyOneIso, Iso.trans_hom]
  rw [← Category.assoc, HomologicalComplex.homologyIsoCokernelOfZeroOutgoing_naturality,
    Category.assoc, actualFiniteDifferentialCokernelProjection_chart]

end CharacteristicTwo

end ModuleCat.CountableRoos.Realization
