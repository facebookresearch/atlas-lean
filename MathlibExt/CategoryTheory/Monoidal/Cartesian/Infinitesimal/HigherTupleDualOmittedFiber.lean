/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedSelect
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber

/-!
# Restricting a prescribed dual fiber with zero omitted scalars

Above an injectively selected scalar tuple, each unselected epsilon coordinate must
annihilate the products of `k` selected scalar coordinates. These conditions are independent
of the selected epsilon directions and permit a section by zero padding.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

local notation "lin[" a "," b "," w "]" =>
  (∑ j, b (w j) * ∏ l ∈ Finset.univ.erase j, a (w l))

private theorem prod_erase_position {H : Type*} [CommMonoid H] {k : ℕ}
    (f : Fin (k + 1) → H) (j : Fin (k + 1)) :
    (∏ l ∈ Finset.univ.erase j, f l) = ∏ l : Fin k, f (j.succAbove l) := by
  have hs : Finset.univ.erase j = (Finset.univ : Finset (Fin k)).map j.succAboveEmb := by
    ext l
    simp [Fin.exists_succAbove_eq_iff]
  rw [hs, Finset.prod_map]
  rfl

private theorem split_words {H : Type*} [CommRing H] {k n m : ℕ}
    (e : Fin m ↪ Fin n) (a b : Fin n → H) (hz : ∀ i ∉ Set.range e, a i = 0) :
    (∀ w : Fin (k + 1) → Fin n, lin[a,b,w] = 0) ↔
      (∀ w : Fin (k + 1) → Fin m, lin[a ∘ e,b ∘ e,w] = 0) ∧
      (∀ i ∉ Set.range e, ∀ v : Fin k → Fin m, b i * (∏ l, a (e (v l))) = 0) := by
  classical
  have erase_zero (w : Fin (k + 1) → Fin n) (j l : Fin (k + 1))
      (hl : w l ∉ Set.range e) (hne : l ≠ j) : (∏ t ∈ Finset.univ.erase j, a (w t)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) (hz _ hl)
  constructor
  · intro h
    refine ⟨fun w ↦ h (e ∘ w), fun i hi v ↦ ?_⟩
    let w : Fin (k + 1) → Fin n := Fin.cons i (e ∘ v)
    have hi' : w 0 ∉ Set.range e := hi
    have hw := h w
    rw [Finset.sum_eq_single (0 : Fin (k + 1))] at hw
    · rw [prod_erase_position] at hw
      simpa only [w, Fin.cons_zero, Fin.succAbove_zero, Fin.cons_succ, Function.comp_apply]
        using hw
    · intro j _ hj
      rw [erase_zero w j 0 hi' (Ne.symm hj), mul_zero]
    · simp
  · rintro ⟨used, omitted⟩ w
    by_cases hw : ∀ j, w j ∈ Set.range e
    · choose v hv using hw
      have he : e ∘ v = w := funext hv
      rw [← he]
      exact used v
    · obtain ⟨j, hj⟩ := not_forall.mp hw
      rw [Finset.sum_eq_single j]
      · rw [prod_erase_position]
        by_cases h : ∀ l : Fin k, w (j.succAbove l) ∈ Set.range e
        · choose v hv using h
          simp_rw [← hv]
          exact omitted _ hj v
        · obtain ⟨l, hl⟩ := not_forall.mp h
          rw [Finset.prod_eq_zero (Finset.mem_univ l) (hz _ hl), mul_zero]
      · intro l _ hne
        rw [erase_zero w l j hj (Ne.symm hne), mul_zero]
      · simp

universe u

variable {R : CommRingObjCat (Type u)} {T : Type u} (k n m : ℕ)
  (y : T ⟶ higherInfinitesimalsTuple R.X k n) (e : Fin m ↪ Fin n)

local notation "E" => dualNumberObj (CommRingObjCat.X R)
local notation "aug" => (CommRingObjCat.Hom.mk (dualNumberObj.fstHom R.X) : CommRingObjCat.mk E ⟶ R)
local notation "point[" r "," v "]" =>
  {x : T ⟶ higherInfinitesimalsTuple E k r // x ≫ map k r aug = v}
local notation "scalar" => (fun i ↦ y ≫ coord R.X k n i)
local notation "selected" => y ≫ select R.X k (DFunLike.coe e)
local notation "Omitted" => {i : Fin n // i ∉ Set.range (DFunLike.coe e)}

private abbrev omittedDirections :=
  ∀ _i : Omitted, {b : T ⟶ R.X //
    ∀ v : Fin k → Fin m, b * (∏ l, scalar (e (v l))) = 0}

/-- When omitted scalar coordinates are zero, restriction of the original dual fiber is
projection onto the selected fiber, with one independent annihilator choice per omitted
label. An omitted epsilon coordinate annihilates every product of `k` selected scalars.
Setting those choices to zero gives a section of the native restriction map. -/
def dualPrescribedFiberZeroOmittedEquiv (hz : ∀ i ∉ Set.range e, scalar i = 0) :
    point[n,y] ≃ point[m,selected] ×
      (∀ _i : Omitted, {b : T ⟶ R.X //
        ∀ v : Fin k → Fin m, b * (∏ l, scalar (e (v l))) = 0}) := by
  classical
  let full := dualPrescribedFiberEquiv k n y
  let small := dualPrescribedFiberEquiv k m selected
  let restrict (x : point[n,y]) : point[m,selected] :=
    ⟨x.val ≫ select E k e, by
      rw [Category.assoc, ← map_select k n aug e, ← Category.assoc, x.property]⟩
  have scalar_eq (i : Fin m) : selected ≫ coord R.X k m i = scalar (e i) := by
    rw [Category.assoc, select_coord]
  let read (x : point[n,y]) : omittedDirections k n m y e := fun i ↦
    ⟨(full x).val i.val, (split_words e scalar _ hz).1 (full x).property |>.2 i.val i.property⟩
  let fill (x : point[m,selected]) (b : omittedDirections k n m y e) (i : Fin n) : T ⟶ R.X :=
    Function.extend e (small x).val (fun j ↦ if h : j ∉ Set.range e then (b ⟨j, h⟩).val else 0) i
  have fill_used (x : point[m,selected]) (b : omittedDirections k n m y e) (j : Fin m) :
      fill x b (e j) = (small x).val j := e.injective.extend_apply _ _ _
  have fill_omitted (x : point[m,selected]) (b : omittedDirections k n m y e) (i : Omitted) :
      fill x b i.val = (b i).val := by
    unfold fill
    rw [Function.extend_apply' _ _ _ i.property, dite_eq_left i.property]
  let direction (p : point[m,selected] × omittedDirections k n m y e) :=
    (show {d : Fin n → (T ⟶ R.X) // ∀ w : Fin (k + 1) → Fin n, lin[scalar,d,w] = 0} from
      ⟨fill p.1 p.2, (split_words e scalar _ hz).2 ⟨fun w ↦ by
        simpa only [Function.comp_apply, fill_used, scalar_eq] using (small p.1).property w,
        fun i hi v ↦ by
          rw [fill_omitted p.1 p.2 ⟨i, hi⟩]
          exact (p.2 ⟨i, hi⟩).property v⟩⟩)
  let assemble (p : point[m,selected] × omittedDirections k n m y e) := full.symm (direction p)
  have chosen (x : point[n,y]) (i : Fin m) :
      (small (restrict x)).val i = (full x).val (e i) := by
    have h := (dualPrescribedFiberEquiv_select k n m y e).1 x
    exact congrArg (fun z ↦ z.val i) h
  refine ⟨fun x ↦ (restrict x, read x), assemble, ?_, ?_⟩
  · intro x
    apply full.injective
    change full (full.symm (direction (restrict x, read x))) = full x
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    funext i
    change fill (restrict x) (read x) i = (full x).val i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [fill_used, chosen]
    · exact fill_omitted (restrict x) (read x) ⟨i, hi⟩
  · intro p
    have h : full (assemble p) = direction p := Equiv.apply_symm_apply full _
    apply Prod.ext
    · apply small.injective
      apply Subtype.ext
      funext j
      change (small (restrict (assemble p))).val j = (small p.1).val j
      rw [chosen, h]
      exact fill_used p.1 p.2 j
    · funext i
      apply Subtype.ext
      change (full (assemble p)).val i.val = (p.2 i).val
      rw [h]
      exact fill_omitted p.1 p.2 i

end CategoryTheory.higherInfinitesimalsTuple
