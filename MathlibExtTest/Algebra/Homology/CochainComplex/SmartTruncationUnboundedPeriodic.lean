/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.CochainComplex.NaturalDiagramHomotopy
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero unbounded periodic client of smart-truncation homotopies

Every term of the input is `ℚ`. Its differential is the identity in even
degrees and zero in odd degrees, so the terms extend nontrivially in both
directions. The odd-degree reverse identities give an actual contraction.

The cases below call the public smart-truncation homotopies, transition maps
and natural-diagram interfaces. Cuts `2` and `4` give nonzero stages and a
proper transition: degree `3` is absent from the lower stage and nonzero in
the upper one. The identity and zero chain maps remain distinct even though
their induced maps agree in the homotopy category.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace SmartTruncationUnboundedPeriodic

local notation "Q" => ModuleCat.of ℚ ℚ
local notation "c" => ComplexShape.up ℤ

def differential (n : ℤ) : Q ⟶ Q := if n % 2 = 0 then 𝟙 Q else 0

theorem differential_comp (n : ℤ) : differential n ≫ differential (n + 1) = 0 := by
  by_cases hn : n % 2 = 0
  · have hn' : (n + 1) % 2 ≠ 0 := by omega
    simp only [differential, if_pos hn, if_neg hn', comp_zero]
  · simp only [differential, if_neg hn, zero_comp]

def periodic : CochainComplex (ModuleCat ℚ) ℤ :=
  CochainComplex.of (fun _ => Q) differential differential_comp

theorem periodic_X (n : ℤ) : periodic.X n = Q := rfl

theorem periodic_d_next (n : ℤ) : periodic.d n (n + 1) = differential n := by
  simp only [periodic, CochainComplex.of.d, dif_pos rfl,
    eqToHom_refl, Category.comp_id]

theorem periodic_d_prev (n : ℤ) : periodic.d (n - 1) n = differential (n - 1) := by
  have hn : n - 1 + 1 = n := by omega
  simp only [periodic, CochainComplex.of.d, dif_pos hn,
    eqToHom_refl, Category.comp_id]

def reverseHom (n m : ℤ) : periodic.X n ⟶ periodic.X m :=
  if m + 1 = n ∧ n % 2 ≠ 0 then 𝟙 Q else 0

theorem reverseHom_zero (n m : ℤ) (hrel : ¬ (ComplexShape.up ℤ).Rel m n) :
    reverseHom n m = 0 := by
  change ¬ m + 1 = n at hrel
  simp only [reverseHom, hrel, false_and, if_false]

def contraction : _root_.Homotopy (𝟙 periodic) (0 : periodic ⟶ periodic) where
  hom := reverseHom
  zero := reverseHom_zero
  comm n := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n from
        by change n - 1 + 1 = n; omega),
      periodic_d_next, periodic_d_prev]
    have hprev : n - 1 + 1 = n := by omega
    by_cases hn : n % 2 = 0
    · have hn' : (n + 1) % 2 ≠ 0 := by omega
      simp [differential, reverseHom, hn, hn', hprev]
    · have hn' : (n - 1) % 2 = 0 := by omega
      have hnext : (n + 1) % 2 = 0 := by omega
      simp [differential, reverseHom, hn, hn', hnext, hprev]

theorem Q_not_isZero : ¬ IsZero Q := by
  intro hQ
  have hh : (𝟙 Q : Q ⟶ Q) = 0 := hQ.eq_of_src _ _
  have hvalue := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hh
  norm_num at hvalue

theorem periodic_X_not_isZero (n : ℤ) : ¬ IsZero (periodic.X n) := Q_not_isZero

theorem periodic_no_lower_term_bound :
    ∀ b : ℤ, ∃ n : ℤ, n < b ∧ ¬ IsZero (periodic.X n) := by
  intro b
  exact ⟨b - 1, by omega, periodic_X_not_isZero _⟩

theorem periodic_no_upper_term_bound :
    ∀ b : ℤ, ∃ n : ℤ, b < n ∧ ¬ IsZero (periodic.X n) := by
  intro b
  exact ⟨b + 1, by omega, periodic_X_not_isZero _⟩

theorem periodic_id_ne_zero : (𝟙 periodic : periodic ⟶ periodic) ≠ 0 := by
  intro hh
  have hz : IsZero periodic := (IsZero.iff_id_eq_zero _).2 hh
  exact periodic_X_not_isZero 0
    ((HomologicalComplex.eval (ModuleCat ℚ) c 0).map_isZero hz)

def upperChart (cut n : ℤ) (hn : n < cut) : (periodic.truncLE cut).X n ≅ Q := by
  letI : IsIso ((periodic.ιTruncLE cut).f n) :=
    CochainComplex.isIso_iotaTruncLE_f_of_lt periodic cut n hn
  exact asIso ((periodic.ιTruncLE cut).f n)

def lowerChart (cut n : ℤ) (hn : cut < n) : (periodic.truncGE cut).X n ≅ Q := by
  letI := CochainComplex.isIso_piTruncGE_f_of_lt periodic cut n hn
  exact (asIso ((periodic.πTruncGE cut).f n)).symm

theorem upperChart_hom (cut n : ℤ) (hn : n < cut) :
    (upperChart cut n hn).hom = (periodic.ιTruncLE cut).f n := rfl

theorem lowerChart_inv (cut n : ℤ) (hn : cut < n) :
    (lowerChart cut n hn).inv = (periodic.πTruncGE cut).f n := rfl

theorem upper_stage_nonzero (cut n : ℤ) (hn : n < cut) :
    ¬ IsZero ((periodic.truncLE cut).X n) := by
  intro hzero
  exact Q_not_isZero (hzero.of_iso (upperChart cut n hn).symm)

theorem lower_stage_nonzero (cut n : ℤ) (hn : cut < n) :
    ¬ IsZero ((periodic.truncGE cut).X n) := by
  intro hzero
  exact Q_not_isZero (hzero.of_iso (lowerChart cut n hn).symm)

theorem upper_hom_coordinate (cut : ℤ) (hcut : 1 < cut) :
    (upperChart cut 1 hcut).inv ≫ (contraction.smartTruncLE cut).hom 1 0 ≫
        (upperChart cut 0 (by omega)).hom = 𝟙 Q := by
  have hfac : (contraction.smartTruncLE cut).hom 1 0 ≫
      (upperChart cut 0 (by omega)).hom =
        (upperChart cut 1 hcut).hom ≫ reverseHom 1 0 :=
    Homotopy.smartTruncLE_hom_iota contraction cut 1 0
  calc
    _ = (upperChart cut 1 hcut).inv ≫
        (upperChart cut 1 hcut).hom ≫ reverseHom 1 0 :=
      congrArg (fun z : (periodic.truncLE cut).X 1 ⟶ Q =>
        (upperChart cut 1 hcut).inv ≫ z) hfac
    _ = reverseHom 1 0 := Iso.inv_hom_id_assoc _ _
    _ = 𝟙 Q := by norm_num [reverseHom]

theorem lower_hom_coordinate (cut : ℤ) (hcut : cut < 0) :
    (lowerChart cut 1 (by omega)).inv ≫ (contraction.smartTruncGE cut).hom 1 0 ≫
        (lowerChart cut 0 hcut).hom = 𝟙 Q := by
  have hfac : (lowerChart cut 1 (by omega)).inv ≫
      (contraction.smartTruncGE cut).hom 1 0 ≫ (lowerChart cut 0 hcut).hom =
        reverseHom 1 0 ≫ (lowerChart cut 0 hcut).inv ≫
          (lowerChart cut 0 hcut).hom :=
    Homotopy.pi_smartTruncGE_hom_assoc contraction cut 1 0 _
  calc
    _ = reverseHom 1 0 ≫ (lowerChart cut 0 hcut).inv ≫
        (lowerChart cut 0 hcut).hom := hfac
    _ = reverseHom 1 0 ≫ 𝟙 Q :=
      congrArg (fun z : Q ⟶ Q => reverseHom 1 0 ≫ z)
        (Iso.inv_hom_id (lowerChart cut 0 hcut))
    _ = reverseHom 1 0 := Category.comp_id _
    _ = 𝟙 Q := by norm_num [reverseHom]

theorem transition_coordinate {a b : ℤ} (hab : a ≤ b) (n : ℤ) (hna : n < a) :
    (upperChart a n hna).inv ≫ (periodic.smartTruncLETransition hab).f n ≫
        (upperChart b n (by omega)).hom = 𝟙 Q := by
  have hfac : (periodic.smartTruncLETransition hab).f n ≫
      (upperChart b n (by omega)).hom = (upperChart a n hna).hom :=
    CochainComplex.smartTruncLETransition_f_iota (K := periodic) hab n
  calc
    _ = (upperChart a n hna).inv ≫ (upperChart a n hna).hom :=
      congrArg (fun z : (periodic.truncLE a).X n ⟶ Q =>
        (upperChart a n hna).inv ≫ z) hfac
    _ = 𝟙 Q := Iso.inv_hom_id _

theorem transition_two_four_not_isIso :
    ¬ IsIso (periodic.smartTruncLETransition (show (2 : ℤ) ≤ 4 by omega)) := by
  intro hiso
  letI := hiso
  have hsource : IsZero ((periodic.truncLE 2).X 3) :=
    (periodic.truncLE 2).isZero_of_isStrictlyLE 2 3 (by omega)
  let e := (HomologicalComplex.eval (ModuleCat ℚ) c 3).mapIso
    (asIso (periodic.smartTruncLETransition (show (2 : ℤ) ≤ 4 by omega)))
  exact upper_stage_nonzero 4 3 (by omega) (hsource.of_iso e.symm)

theorem upper_stage_id_ne_zero :
    (𝟙 (periodic.truncLE 2) : periodic.truncLE 2 ⟶ periodic.truncLE 2) ≠ 0 := by
  intro hh
  have hz : IsZero (periodic.truncLE 2) := (IsZero.iff_id_eq_zero _).2 hh
  exact upper_stage_nonzero 2 0 (by omega)
    ((HomologicalComplex.eval (ModuleCat ℚ) c 0).map_isZero hz)

theorem filtration_maps_distinct :
    CochainComplex.smartTruncLEFiltrationMap (𝟙 periodic) ≠
      CochainComplex.smartTruncLEFiltrationMap (0 : periodic ⟶ periodic) := by
  intro hh
  have hcut : CochainComplex.truncLEMap (𝟙 periodic) 2 =
      CochainComplex.truncLEMap (0 : periodic ⟶ periodic) 2 :=
    congrArg (fun f => f.app 2) hh
  have hcomponent := congr_hom hcut 0
  have hid : (CochainComplex.truncLEMap (𝟙 periodic) 2).f 0 =
      𝟙 ((periodic.truncLE 2).X 0) :=
    congr_hom (HomologicalComplex.truncLEMap_id periodic
      (ComplexShape.embeddingUpIntLE 2)) 0
  have hsame : (CochainComplex.truncLEMap (0 : periodic ⟶ periodic) 2).f 0 =
      𝟙 ((periodic.truncLE 2).X 0) := hcomponent.symm.trans hid
  have hnat : (CochainComplex.truncLEMap (0 : periodic ⟶ periodic) 2).f 0 ≫
      (periodic.ιTruncLE 2).f 0 = 0 := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, comp_zero] using
      congr_hom (CochainComplex.ιTruncLE_naturality
        (0 : periodic ⟶ periodic) 2) 0
  have hz : (periodic.ιTruncLE 2).f 0 = 0 := by
    calc
      _ = 𝟙 ((periodic.truncLE 2).X 0) ≫ (periodic.ιTruncLE 2).f 0 :=
        (Category.id_comp _).symm
      _ = (CochainComplex.truncLEMap (0 : periodic ⟶ periodic) 2).f 0 ≫
          (periodic.ιTruncLE 2).f 0 :=
        congrArg (fun z : (periodic.truncLE 2).X 0 ⟶ (periodic.truncLE 2).X 0 =>
          z ≫ (periodic.ιTruncLE 2).f 0) hsame.symm
      _ = 0 := hnat
  have hchart : (upperChart 2 0 (by omega)).hom =
      (0 : (periodic.truncLE 2).X 0 ⟶ Q) := hz
  have hQ : (𝟙 Q : Q ⟶ Q) = 0 := by
    calc
      𝟙 Q = (upperChart 2 0 (by omega)).inv ≫
          (upperChart 2 0 (by omega)).hom := (Iso.inv_hom_id _).symm
      _ = (upperChart 2 0 (by omega)).inv ≫
          (0 : (periodic.truncLE 2).X 0 ⟶ Q) :=
        congrArg (fun z : (periodic.truncLE 2).X 0 ⟶ Q =>
          (upperChart 2 0 (by omega)).inv ≫ z) hchart
      _ = 0 := comp_zero
  have hvalue := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hQ
  norm_num at hvalue

example : ¬ IsZero (periodic.X (-20)) := periodic_X_not_isZero _

example : ¬ IsZero (periodic.X 20) := periodic_X_not_isZero _

example : ∀ b : ℤ, ∃ n : ℤ, n < b ∧ ¬ IsZero (periodic.X n) :=
  periodic_no_lower_term_bound

example : ∀ b : ℤ, ∃ n : ℤ, b < n ∧ ¬ IsZero (periodic.X n) :=
  periodic_no_upper_term_bound

example : (𝟙 periodic : periodic ⟶ periodic) ≠ 0 := periodic_id_ne_zero

example : ¬ IsZero ((periodic.truncLE 2).X 0) := upper_stage_nonzero _ _ (by omega)

example : ¬ IsZero ((periodic.truncLE 4).X 3) := upper_stage_nonzero _ _ (by omega)

example : ¬ IsZero ((periodic.truncGE (-2)).X 0) := lower_stage_nonzero _ _ (by omega)

example :
    ¬ IsIso (periodic.smartTruncLETransition (show (2 : ℤ) ≤ 4 by omega)) :=
  transition_two_four_not_isIso

example :
    (upperChart 2 0 (by omega)).inv ≫
        (periodic.smartTruncLETransition (show (2 : ℤ) ≤ 4 by omega)).f 0 ≫
        (upperChart 4 0 (by omega)).hom = 𝟙 Q :=
  transition_coordinate (by omega) 0 (by omega)

example :
    (upperChart 2 1 (by omega)).inv ≫ (contraction.smartTruncLE 2).hom 1 0 ≫
        (upperChart 2 0 (by omega)).hom = 𝟙 Q :=
  upper_hom_coordinate 2 (by omega)

example :
    (upperChart 4 1 (by omega)).inv ≫ (contraction.smartTruncLE 4).hom 1 0 ≫
        (upperChart 4 0 (by omega)).hom = 𝟙 Q :=
  upper_hom_coordinate 4 (by omega)

example :
    (lowerChart (-2) 1 (by omega)).inv ≫ (contraction.smartTruncGE (-2)).hom 1 0 ≫
        (lowerChart (-2) 0 (by omega)).hom = 𝟙 Q :=
  lower_hom_coordinate (-2) (by omega)

example : (contraction.smartTruncLE 0).hom 1 0 = 0 :=
  Homotopy.smartTruncLE_hom_target_boundary contraction 0 1

example : (contraction.smartTruncGE 1).hom 1 0 = 0 :=
  Homotopy.smartTruncGE_hom_source_boundary contraction 1 0

example :
    (periodic.smartTruncLETransition (show (2 : ℤ) ≤ 4 by omega)).f 1 ≫
        (contraction.smartTruncLE 4).hom 1 0 =
      (contraction.smartTruncLE 2).hom 1 0 ≫
        (periodic.smartTruncLETransition (show (2 : ℤ) ≤ 4 by omega)).f 0 :=
  CochainComplex.smartTruncLETransition_homotopy_naturality contraction (by omega) 1 0

example :
    CochainComplex.smartTruncLEFiltrationMap (𝟙 periodic) ≠
      CochainComplex.smartTruncLEFiltrationMap (0 : periodic ⟶ periodic) :=
  filtration_maps_distinct

example :
    Functor.whiskerRight (CochainComplex.smartTruncLEFiltrationMap (𝟙 periodic))
        (HomotopyCategory.quotient (ModuleCat ℚ) c) =
      Functor.whiskerRight (CochainComplex.smartTruncLEFiltrationMap (0 : periodic ⟶ periodic))
        (HomotopyCategory.quotient (ModuleCat ℚ) c) :=
  CochainComplex.smartTruncLEFiltrationMap_quotient_eq contraction

example :
    (CochainComplex.smartTruncLEFiltrationNaturalHomotopy contraction).app 2 =
      contraction.smartTruncLE 2 :=
  CochainComplex.smartTruncLEFiltrationNaturalHomotopy_app contraction 2

example (n : ℤ) :
    homologyMap (CochainComplex.truncLEMap (𝟙 periodic) 2) n =
      homologyMap (CochainComplex.truncLEMap (0 : periodic ⟶ periodic) 2) n :=
  CochainComplex.homologyMap_smartTruncLE_eq contraction 2 n

example (n : ℤ) :
    homologyMap (CochainComplex.truncGEMap (𝟙 periodic) (-2)) n =
      homologyMap (CochainComplex.truncGEMap (0 : periodic ⟶ periodic) (-2)) n :=
  CochainComplex.homologyMap_smartTruncGE_eq contraction (-2) n

end SmartTruncationUnboundedPeriodic
