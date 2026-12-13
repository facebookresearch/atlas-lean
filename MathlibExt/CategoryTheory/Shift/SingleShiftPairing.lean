/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Shift.ShiftSequence
public import Mathlib.CategoryTheory.Shift.SingleFunctors

meta import Lean.Elab.Tactic.Omega

/-!
# Pairing a singleton shift with a cohomological shift

The positive-shift and negative-shift constructions give the same map from
`H^(p+q)(S_q X)` to `H^p(S_0 X)`. Both use the original singleton and shift-sequence
coherence maps. The identity follows from their addition and zero laws.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uC vC uE vE uA vA

namespace CategoryTheory.SingleFunctors

variable {C : Type uC} [Category.{vC} C] {E : Type uE} [Category.{vE} E] [HasShift E ℤ]

/-- The inverse negative singleton shift, shifted back positively, is the
positive singleton shift after the actual inverse-shift counit. -/
theorem inv_neg_shift_comp (S : SingleFunctors C E ℤ) (q : ℤ) (X : C) :
    ((S.shiftIso (-q) q 0 (by omega)).inv.app X)⟦q⟧' ≫
      (shiftFunctorCompIsoId E (-q) q (by omega)).hom.app ((S.functor 0).obj X) =
    (S.shiftIso q 0 q (add_zero q)).hom.app X := by
  let e := (S.shiftIso (-q) q 0 (by omega)).app X
  let d := (S.shiftIso q 0 q (add_zero q)).app X
  let c := (shiftFunctorAdd' E (-q) q 0 (by omega)).app ((S.functor 0).obj X)
  let z := (shiftFunctorZero E ℤ).app ((S.functor 0).obj X)
  have hAdd : z.hom = c.hom ≫ e.hom⟦q⟧' ≫ d.hom := by
    simpa only [SingleFunctors.shiftIso_zero_hom_app] using
      S.shiftIso_add'_hom_app q (-q) 0 (by omega) 0 q 0 (add_zero q) (by omega) X
  have hPair : e.hom⟦q⟧' ≫ d.hom =
      (shiftFunctorCompIsoId E (-q) q (by omega)).hom.app ((S.functor 0).obj X) := by
    apply (cancel_epi c.hom).mp
    change c.hom ≫ (e.hom⟦q⟧' ≫ d.hom) = c.hom ≫ (c.inv ≫ z.hom)
    rw [Iso.hom_inv_id_assoc]
    exact hAdd.symm
  apply (cancel_epi ((shiftFunctor E q).map e.hom)).mp
  change e.hom⟦q⟧' ≫ (e.inv⟦q⟧' ≫
      (shiftFunctorCompIsoId E (-q) q (by omega)).hom.app ((S.functor 0).obj X)) =
    e.hom⟦q⟧' ≫ d.hom
  rw [← Category.assoc, ← Functor.map_comp, e.hom_inv_id,
    Functor.map_id, Category.id_comp]
  exact hPair.symm

end CategoryTheory.SingleFunctors

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] {E : Type uE} [Category.{vE} E] [HasShift E ℤ]
variable {A : Type uA} [Category.{vA} A]

/-- Positive and negative shift pairings agree using the actual coherence
of a shift sequence and a singleton family. -/
theorem singleShiftPairing (H : E ⥤ A) [H.ShiftSequence ℤ]
    (S : SingleFunctors C E ℤ) (p q : ℤ) (X : C) :
    (H.shiftIso q p (p + q) (by omega)).inv.app ((S.functor q).obj X) ≫
        (H.shift p).map ((S.shiftIso q 0 q (add_zero q)).hom.app X) =
      (H.shift (p + q)).map ((S.shiftIso (-q) q 0 (by omega)).inv.app X) ≫
        (H.shiftIso (-q) (p + q) p (by omega)).hom.app ((S.functor 0).obj X) := by
  let f := (S.shiftIso (-q) q 0 (by omega)).inv.app X
  let e := (H.shiftIso q p (p + q) (by omega)).app ((S.functor q).obj X)
  have hPair : (H.shift p).map ((S.shiftIso q 0 q (add_zero q)).hom.app X) =
      e.hom ≫ H.shiftMap f (p + q) p (by omega) := by
    have h := H.shiftIso_hom_app_comp_shiftMap_of_add_eq_zero f q
      (by omega) (p + q) p (by omega)
    change e.hom ≫ H.shiftMap f (p + q) p (by omega) =
      (H.shift p).map (f⟦q⟧' ≫
        (shiftFunctorCompIsoId E (-q) q (by omega)).hom.app ((S.functor 0).obj X)) at h
    dsimp only [f] at h
    rw [SingleFunctors.inv_neg_shift_comp] at h
    exact h.symm
  apply (cancel_epi e.hom).mp
  change e.hom ≫ (e.inv ≫
      (H.shift p).map ((S.shiftIso q 0 q (add_zero q)).hom.app X)) =
    e.hom ≫ H.shiftMap f (p + q) p (by omega)
  rw [Iso.hom_inv_id_assoc]
  exact hPair

end CategoryTheory.Functor
