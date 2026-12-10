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

public import MathlibExt.Algebra.Homology.CountableRoos.FiniteCohomologyTower
public import MathlibExt.Algebra.Homology.CountableRoos.RectangularDifference

/-!
# Actual full finite-tail quotients and vanishing of their H¹

The original full finite-tail quotient has `n + 1` source and `n` target
coordinates. The native quotient fan gives these charts, with the original
quotient map retaining the corresponding prefixes. Its actual differential
is the rectangular difference matrix. The proven finite backward solution
makes that matrix epic and hence makes the actual finite quotient H¹ zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open LinearMap.CountableRoos
open HomologicalComplex₂.CountableRoos

universe u v

namespace ModuleCat.CountableRoos.Realization

attribute [local instance] moduleCountableExactProducts

variable {k : Type u} [CommRing k] [CharP k 2]
  {V : Type v} [AddCommGroup V] [Module k V]

abbrev fullFiniteQuotient (ρ : V →ₗ[k] V) (n : ℕ) :=
  (K ρ).dualResolutionFiniteTailQuotient 0 ((n + 1 : ℕ) : ℤ) (by omega)

def fullFiniteProjection (ρ : V →ₗ[k] V) (n : ℕ) :
    (K ρ).dualResolutionTail 0 ⟶ fullFiniteQuotient ρ n :=
  cokernel.π ((K ρ).dualResolutionTailMap 0 ((n + 1 : ℕ) : ℤ) (by omega))

abbrev FullFiniteIndex (n : ℕ) (a : Fin 2) := Fin (n + 1 - a.val)

def fullPrefix (n : ℕ) (a : Fin 2) : Sequences V →ₗ[k] FullFiniteIndex n a → V :=
  LinearMap.pi (fun i => LinearMap.proj i.val)

theorem fullPrefix_difference (ρ : V →ₗ[k] V) (n : ℕ) :
    (fullPrefix n (1 : Fin 2)).comp (difference ρ) =
      (rectangularDifference ρ n).comp (fullPrefix n (0 : Fin 2)) := by
  ext a i
  rfl

def fullFiniteRowIso (ρ : V →ₗ[k] V) (a : Fin 2) (n m : ℕ)
    (hm : m < n + 1) (ha : a.val ≤ m) :
    (K ρ).dualResolutionFiniteQuotientDegreeRowFamily 0 (a.val : ℤ) (n + 1) m ≅
      coefficient (k := k) (V := V) :=
  eqToIso (by simp only [HomologicalComplex₂.dualResolutionFiniteQuotientDegreeRowFamily,
    dif_pos hm]) ≪≫ cellDegreeIso ρ a ((a.val : ℤ) - m) m (by omega) (by omega)

def fullFiniteDegreeFan (ρ : V →ₗ[k] V) (a : Fin 2) (n : ℕ) :
    Fan (fun _ : FullFiniteIndex n a => coefficient (k := k) (V := V)) :=
  Fan.mk ((fullFiniteQuotient ρ n).X (a.val : ℤ)) (fun i =>
    ((K ρ).dualResolutionFiniteQuotientDegreeFan 0 (a.val : ℤ) (n + 1)).π.app
      (Discrete.mk (a.val + i.val)) ≫
        (fullFiniteRowIso ρ a n (a.val + i.val) (by have hi := i.isLt; omega) (by omega)).hom)

def fullFiniteDegreeFanIsLimit (ρ : V →ₗ[k] V) (a : Fin 2) (n : ℕ) :
    IsLimit (fullFiniteDegreeFan ρ a n) := by
  let L := (K ρ).dualResolutionFiniteQuotientDegreeFanIsLimit 0 (a.val : ℤ) (n + 1)
  let convert (s : Fan (fun _ : FullFiniteIndex n a => coefficient (k := k) (V := V))) :=
    Fan.mk s.pt (fun m => if h : m < n + 1 ∧ a.val ≤ m then
      s.π.app (Discrete.mk (⟨m - a.val, by omega⟩ : FullFiniteIndex n a)) ≫
        (fullFiniteRowIso ρ a n m h.1 h.2).inv else 0)
  let lift (s : Fan (fun _ : FullFiniteIndex n a => coefficient (k := k) (V := V))) :=
    L.lift (convert s)
  refine { lift := lift, fac := ?_, uniq := ?_ }
  · intro s j
    rcases j with ⟨i⟩
    have h : a.val + i.val < n + 1 ∧ a.val ≤ a.val + i.val := by
      have hi := i.isLt
      omega
    have hidx : (⟨a.val + i.val - a.val, by omega⟩ : FullFiniteIndex n a) = i :=
      Fin.ext (by omega)
    change (lift s ≫
      ((K ρ).dualResolutionFiniteQuotientDegreeFan 0 (a.val : ℤ) (n + 1)).π.app
        (Discrete.mk (a.val + i.val))) ≫
          (fullFiniteRowIso ρ a n (a.val + i.val) h.1 h.2).hom = _
    rw [show lift s ≫
      ((K ρ).dualResolutionFiniteQuotientDegreeFan 0 (a.val : ℤ) (n + 1)).π.app
        (Discrete.mk (a.val + i.val)) = (convert s).π.app (Discrete.mk (a.val + i.val)) from
      L.fac (convert s) (Discrete.mk (a.val + i.val))]
    simp only [convert, dif_pos h, hidx, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro s g hg
    apply L.hom_ext
    intro j
    rcases j with ⟨m⟩
    by_cases h : m < n + 1 ∧ a.val ≤ m
    · let i : FullFiniteIndex n a := ⟨m - a.val, by omega⟩
      have hm : a.val + i.val = m := by dsimp [i]; omega
      rw [L.fac]
      have hh := congrArg (fun f => f ≫ (fullFiniteRowIso ρ a n m h.1 h.2).inv)
        (hg (Discrete.mk i))
      simpa only [fullFiniteDegreeFan, convert, dif_pos h, hm, Category.assoc,
        Iso.hom_inv_id, Category.comp_id] using hh
    · have hz : IsZero ((K ρ).dualResolutionFiniteQuotientDegreeRowFamily 0 (a.val : ℤ) (n + 1) m) := by
        by_cases hm : m < n + 1
        · have ha : m < a.val := by omega
          have hcell : ¬ Cell 0 none ((a.val : ℤ) - m) m := by
            intro hc
            have ha' := a.isLt
            simp only [Cell] at hc
            omega
          have hx : IsZero ((K ρ).dualResolutionTailDegreeRowFamily 0 (a.val : ℤ) m) :=
            (model_isZero_of_not_cell (coefficient (k := k) (V := V)) 0 (ModuleCat.ofHom ρ)
              none ((a.val : ℤ) - m) m hcell).unop
          simpa only [HomologicalComplex₂.dualResolutionFiniteQuotientDegreeRowFamily,
            dif_pos hm] using hx
        · simpa only [HomologicalComplex₂.dualResolutionFiniteQuotientDegreeRowFamily,
            dif_neg hm] using isZero_zero (ModuleCat k)
      exact hz.eq_of_tgt _ _

def fullFiniteSequenceFan (n : ℕ) (a : Fin 2) :
    Fan (fun _ : FullFiniteIndex n a => coefficient (k := k) (V := V)) :=
  Fan.mk (ModuleCat.of k (FullFiniteIndex n a → V)) (fun i => ModuleCat.ofHom (LinearMap.proj i))

def fullFiniteSequenceFanIsLimit (n : ℕ) (a : Fin 2) :
    IsLimit (fullFiniteSequenceFan (k := k) (V := V) n a) where
  lift s := ModuleCat.ofHom (LinearMap.pi (fun i => (s.π.app (Discrete.mk i)).hom))
  fac s j := by rcases j with ⟨i⟩; ext x; rfl
  uniq s g hg := by ext x i; exact congrArg (fun f => f x) (hg (Discrete.mk i))

def fullFiniteDegreeIso (ρ : V →ₗ[k] V) (a : Fin 2) (n : ℕ) :
    (fullFiniteQuotient ρ n).X (a.val : ℤ) ≅ ModuleCat.of k (FullFiniteIndex n a → V) :=
  (fullFiniteDegreeFanIsLimit ρ a n).conePointUniqueUpToIso
    (fullFiniteSequenceFanIsLimit (k := k) (V := V) n a)

@[reassoc]
theorem fullFiniteDegreeIso_hom_projection (ρ : V →ₗ[k] V) (a : Fin 2) (n : ℕ)
    (i : FullFiniteIndex n a) :
    (fullFiniteDegreeIso ρ a n).hom ≫ ModuleCat.ofHom (LinearMap.proj i) =
      ((K ρ).dualResolutionFiniteQuotientDegreeFan 0 (a.val : ℤ) (n + 1)).π.app
        (Discrete.mk (a.val + i.val)) ≫
          (fullFiniteRowIso ρ a n (a.val + i.val) (by have hi := i.isLt; omega) (by omega)).hom :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk i)

/-- Both rectangular prefixes are the actual original full finite-tail
quotient maps, composed with the original total inclusion. -/
@[reassoc]
theorem fullFiniteProjection_coordinates (ρ : V →ₗ[k] V) (a : Fin 2) (n : ℕ) :
    (fullFiniteProjection ρ n).f (a.val : ℤ) ≫ (fullFiniteDegreeIso ρ a n).hom =
      ((K ρ).dualResolutionTailInclusion 0).f (a.val : ℤ) ≫
        (degreeIso ρ a).hom ≫ ModuleCat.ofHom (fullPrefix n a) := by
  apply (fullFiniteSequenceFanIsLimit (k := k) (V := V) n a).hom_ext
  intro j
  rcases j with ⟨i⟩
  have hp : ModuleCat.ofHom (fullPrefix (k := k) (V := V) n a) ≫
      ModuleCat.ofHom (LinearMap.proj i) = ModuleCat.ofHom (LinearMap.proj i.val) := by ext x; rfl
  have hm : a.val + i.val < n + 1 := by have hi := i.isLt; omega
  simp only [Category.assoc, fullFiniteDegreeIso_hom_projection, hp, degreeIso_hom_projection]
  simp only [fullFiniteProjection, fullFiniteRowIso,
    HomologicalComplex₂.dualResolutionFiniteQuotientDegreeFan, dif_pos hm,
    Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    HomologicalComplex₂.dualResolutionFiniteQuotientDegreeProjection_π_assoc,
    degreeProjection, actualTotalProjection_tailInclusion_assoc, Nat.cast_add, zero_add]
  have hq : (a.val : ℤ) - ((a.val + i.val : ℕ) : ℤ) = -(i.val : ℤ) := by omega
  rw [hq]

theorem fullFiniteDifferential_square (ρ : V →ₗ[k] V) (n : ℕ) :
    (fullFiniteQuotient ρ n).d 0 1 ≫ (fullFiniteDegreeIso ρ (1 : Fin 2) n).hom =
      (fullFiniteDegreeIso ρ (0 : Fin 2) n).hom ≫ ModuleCat.ofHom (rectangularDifference ρ n) := by
  let c := CokernelCofork.ofπ
    (cokernel.π ((K ρ).dualResolutionTailMap 0 ((n + 1 : ℕ) : ℤ) (by omega)))
    (cokernel.condition _)
  let hc := CokernelCofork.mapIsColimit c (cokernelIsCokernel _)
    (HomologicalComplex.eval (ModuleCat k) (.up ℤ) 0)
  letI : Epi ((fullFiniteProjection ρ n).f 0) := Cofork.IsColimit.epi hc
  have hp : ModuleCat.ofHom (difference ρ) ≫ ModuleCat.ofHom (fullPrefix n (1 : Fin 2)) =
      ModuleCat.ofHom (fullPrefix n (0 : Fin 2)) ≫ ModuleCat.ofHom (rectangularDifference ρ n) :=
    ModuleCat.hom_ext (fullPrefix_difference ρ n)
  apply (cancel_epi ((fullFiniteProjection ρ n).f 0)).1
  calc
    _ = ((K ρ).dualResolutionTail 0).d 0 1 ≫ (fullFiniteProjection ρ n).f 1 ≫
        (fullFiniteDegreeIso ρ (1 : Fin 2) n).hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (fullFiniteDegreeIso ρ (1 : Fin 2) n).hom)
        ((fullFiniteProjection ρ n).comm 0 1)
    _ = ((K ρ).dualResolutionTail 0).d 0 1 ≫
        ((K ρ).dualResolutionTailInclusion 0).f 1 ≫ (degreeOneIso ρ).hom ≫
          ModuleCat.ofHom (fullPrefix n (1 : Fin 2)) := by rw [fullFiniteProjection_coordinates]
    _ = ((K ρ).dualResolutionTailInclusion 0).f 0 ≫
        (total ρ).d 0 1 ≫ (degreeOneIso ρ).hom ≫ ModuleCat.ofHom (fullPrefix n (1 : Fin 2)) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (degreeOneIso ρ).hom ≫ ModuleCat.ofHom (fullPrefix n (1 : Fin 2)))
        (((K ρ).dualResolutionTailInclusion 0).comm 0 1).symm
    _ = ((K ρ).dualResolutionTailInclusion 0).f 0 ≫ (degreeZeroIso ρ).hom ≫
        ModuleCat.ofHom (fullPrefix n (0 : Fin 2)) ≫ ModuleCat.ofHom (rectangularDifference ρ n) := by
      simpa only [Category.assoc, hp] using congrArg
        (fun f => ((K ρ).dualResolutionTailInclusion 0).f 0 ≫ f ≫
          ModuleCat.ofHom (fullPrefix n (1 : Fin 2))) (originalDifferential_square ρ)
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ ModuleCat.ofHom (rectangularDifference ρ n))
        (fullFiniteProjection_coordinates ρ (0 : Fin 2) n).symm

theorem fullFinite_degree_isZero (ρ : V →ₗ[k] V) (n : ℕ) (d : ℤ)
    (h₀ : d ≠ 0) (h₁ : d ≠ 1) : IsZero ((fullFiniteQuotient ρ n).X d) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ((K ρ).dualResolutionFiniteQuotientDegreeFanIsLimit 0 d (n + 1)).hom_ext
  intro j
  rcases j with ⟨m⟩
  have hz : IsZero ((K ρ).dualResolutionFiniteQuotientDegreeRowFamily 0 d (n + 1) m) := by
    by_cases hm : m < n + 1
    · have hx : IsZero ((K ρ).dualResolutionTailDegreeRowFamily 0 d m) :=
        (model_isZero_of_total_ne (coefficient (k := k) (V := V)) 0 (ModuleCat.ofHom ρ)
          none (d - m) m (by omega) (by omega)).unop
      simpa only [HomologicalComplex₂.dualResolutionFiniteQuotientDegreeRowFamily,
        dif_pos hm] using hx
    · simpa only [HomologicalComplex₂.dualResolutionFiniteQuotientDegreeRowFamily,
        dif_neg hm] using isZero_zero (ModuleCat k)
  exact hz.eq_of_tgt _ _

theorem fullFinite_homologyOne_isZero (ρ : V →ₗ[k] V) (n : ℕ) :
    IsZero ((fullFiniteQuotient ρ n).homology 1) := by
  have h₂ := fullFinite_degree_isZero ρ n 2 (by omega) (by omega)
  have hg : ((fullFiniteQuotient ρ n).sc 1).g = 0 := by
    change (fullFiniteQuotient ρ n).dFrom 1 = 0
    rw [(fullFiniteQuotient ρ n).dFrom_eq
      (show (.up ℤ).Rel 1 2 by change (1 : ℤ) + 1 = 2; omega), h₂.eq_of_tgt _ 0, zero_comp]
  let e := (fullFiniteQuotient ρ n).homologyIsoCokernelOfZeroOutgoing 0 1
    (by change (0 : ℤ) + 1 = 1; omega) hg ≪≫
      cokernel.mapIso _ _ (fullFiniteDegreeIso ρ (0 : Fin 2) n)
        (fullFiniteDegreeIso ρ (1 : Fin 2) n) (fullFiniteDifferential_square ρ n)
  letI : Epi (ModuleCat.ofHom (rectangularDifference ρ n)) :=
    (ModuleCat.epi_iff_surjective _).mpr (rectangularDifference_surjective ρ n)
  exact (isZero_cokernel_of_epi (ModuleCat.ofHom (rectangularDifference ρ n))).of_iso e

end ModuleCat.CountableRoos.Realization
