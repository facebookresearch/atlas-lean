/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingQuasiIso
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Tactic

/-!
# An integer comparison with nonzero outside terms

Take the direct sum of the integer complex in degree zero and the identity
cofiber of the integer complex in degree -1. The latter has nonzero terms
in degrees -2 and -1 and its native contraction makes it acyclic.

For the nonnegative-to-integer embedding, both boundary differentials
vanish. The extended restriction and the original complex are therefore
quasi-isomorphic, although the outside objects are nonzero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.homotopyCofiber

namespace BoundaryVanishingContractibleIntegerClient

abbrev C := ModuleCat.{0} ℤ
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev d := ComplexShape.up ℤ
abbrev e := ComplexShape.embeddingUpNat
abbrev S : CochainComplex C ℤ := (single C d (0 : ℤ)).obj Z
abbrev L : CochainComplex C ℤ := (single C d (-1 : ℤ)).obj Z
abbrev Q : CochainComplex C ℤ := homotopyCofiber (𝟙 L)
abbrev K : CochainComplex C ℤ := S ⊞ Q

def coneContraction : Homotopy (𝟙 Q) 0 :=
  CochainComplex.mappingCone.homotopyToZeroOfId L

/-- The contractible summand can be removed by a homotopy equivalence. -/
def recovery : HomotopyEquiv K S where
  hom := biprod.fst
  inv := biprod.inl
  homotopyHomInvId := by
    have h : Homotopy
        ((biprod.snd : K ⟶ Q) ≫ (biprod.inr : Q ⟶ K)) 0 := by
      simpa only [Category.comp_id, Category.assoc, comp_zero, zero_comp] using
        (coneContraction.compLeft (biprod.snd : K ⟶ Q)).compRight (biprod.inr : Q ⟶ K)
    have ht :
        (biprod.fst : K ⟶ S) ≫ (biprod.inl : S ⟶ K) +
          (biprod.snd : K ⟶ Q) ≫ (biprod.inr : Q ⟶ K) = 𝟙 K := biprod.total
    simpa only [add_zero, ht] using
      (Homotopy.ofEq (rfl :
        (biprod.fst : K ⟶ S) ≫ (biprod.inl : S ⟶ K) =
          (biprod.fst : K ⟶ S) ≫ (biprod.inl : S ⟶ K))).add h.symm
  homotopyInvHomId := Homotopy.ofEq (by simp)

theorem cone_X_zero_of_ne (q : ℤ) (hq₂ : q ≠ -2) (hq₁ : q ≠ -1) :
    IsZero (Q.X q) := by
  apply HomologicalComplex.homotopyCofiber.isZero_X (𝟙 L) q
  · exact isZero_single_obj_X d (-1 : ℤ) Z q hq₁
  · intro j hj
    exact isZero_single_obj_X d (-1 : ℤ) Z j (by
      change q + 1 = j at hj
      omega)

private theorem cone_zero_X : IsZero (Q.X (0 : ℤ)) :=
  cone_X_zero_of_ne 0 (by decide) (by decide)

private theorem cone_d_to_zero : Q.d (-1) 0 = 0 :=
  cone_zero_X.eq_of_tgt _ _

theorem crossing_d_zero : K.d (-1) 0 = 0 := by
  apply biprodX_ext_from (K := S) (L := Q)
  · rw [(biprod.inl : S ⟶ K).comm (-1) 0]
    simp [S]
  · rw [(biprod.inr : Q ⟶ K).comm (-1) 0, cone_d_to_zero, zero_comp, comp_zero]

theorem outgoing_zero :
    ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0 :=
  outgoingBoundaryVanishing_of_isTruncGE K e

theorem incoming_zero :
    ∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0 := by
  intro j hj
  have hj0 : j = 0 := by
    by_contra h
    have hr : (ComplexShape.up ℕ).Rel (j - 1) j := by
      change j - 1 + 1 = j
      omega
    exact (e.not_boundaryGE_next hr) hj
  subst j
  have hr : d.Rel (-1) (e.f 0) := by
    change (-1 : ℤ) + 1 = 0
    omega
  simpa only [d.prev_eq' hr] using crossing_d_zero

theorem not_incomingClosed : ¬ e.IsTruncLE := by
  intro h
  let : e.IsTruncLE := h
  have hr : d.Rel (-1) (e.f 0) := by
    change (-1 : ℤ) + 1 = 0
    omega
  obtain ⟨j, hj⟩ := e.mem_prev hr
  change (j : ℤ) = -1 at hj
  omega

theorem outside_homology_zero (j : ℤ) (hj : ∀ i, e.f i ≠ j) :
    IsZero (K.homology j) := by
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hj 0 rfl
  have hS : IsZero (S.homology j) :=
    isZero_single_obj_homology d (0 : ℤ) Z j hj0
  exact (Iso.isZero_iff (recovery.toHomologyIso j)).mpr hS

def inclusion : K.stupidTrunc e ⟶ K :=
  ιStupidTruncOfBoundaryVanishing K e outgoing_zero

def projection : K ⟶ K.stupidTrunc e :=
  πStupidTruncOfBoundaryVanishing K e incoming_zero

theorem inclusion_quasiIso : QuasiIso inclusion :=
  (quasiIso_ιStupidTruncOfBoundaryVanishing_iff K e outgoing_zero incoming_zero).2
    outside_homology_zero

theorem projection_quasiIso : QuasiIso projection :=
  (quasiIso_πStupidTruncOfBoundaryVanishing_iff K e outgoing_zero incoming_zero).2
    outside_homology_zero

private theorem integer_object_nonzero : ¬ IsZero Z := by
  intro h
  have hv : (1 : ℤ) = 0 := by
    simpa using congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) (h.eq_of_src (𝟙 Z) 0)
  exact (by decide : (1 : ℤ) ≠ 0) hv

private theorem negative_single_nonzero : ¬ IsZero (L.X (-1 : ℤ)) := by
  intro h
  exact integer_object_nonzero (h.of_iso (singleObjXSelf d (-1 : ℤ) Z).symm)

private theorem cone_negTwo_nonzero : ¬ IsZero (Q.X (-2 : ℤ)) := by
  intro h
  have hr : d.Rel (-2) (-1) := by
    change (-2 : ℤ) + 1 = -1
    omega
  have hi : inlX (𝟙 L) (-1) (-2) hr = 0 := h.eq_of_tgt _ _
  have hh := inlX_fstX (𝟙 L) (-1) (-2) hr
  rw [hi, zero_comp] at hh
  exact negative_single_nonzero ((IsZero.iff_id_eq_zero).2 hh.symm)

private theorem cone_negOne_nonzero : ¬ IsZero (Q.X (-1 : ℤ)) := by
  intro h
  have hi : inrX (𝟙 L) (-1) = 0 := h.eq_of_tgt _ _
  have hh := inrX_sndX (𝟙 L) (-1)
  rw [hi, zero_comp] at hh
  exact negative_single_nonzero ((IsZero.iff_id_eq_zero).2 hh.symm)

private theorem cone_isZero_of_total (j : ℤ) (h : IsZero (K.X j)) :
    IsZero (Q.X j) := by
  rw [IsZero.iff_id_eq_zero]
  have hi : (biprod.inr : Q ⟶ K).f j = 0 := h.eq_of_tgt _ _
  have hh := biprod_inr_snd_f S Q j
  rw [hi, zero_comp] at hh
  exact hh.symm

theorem outside_negTwo_nonzero : ¬ IsZero (K.X (-2 : ℤ)) :=
  fun h => cone_negTwo_nonzero (cone_isZero_of_total (-2) h)

theorem outside_negOne_nonzero : ¬ IsZero (K.X (-1 : ℤ)) :=
  fun h => cone_negOne_nonzero (cone_isZero_of_total (-1) h)

example : QuasiIso inclusion := inclusion_quasiIso
example : QuasiIso projection := projection_quasiIso
example : ¬ IsZero (K.X (-2 : ℤ)) := outside_negTwo_nonzero
example : ¬ IsZero (K.X (-1 : ℤ)) := outside_negOne_nonzero
example : ¬ e.IsTruncLE := not_incomingClosed

end BoundaryVanishingContractibleIntegerClient
