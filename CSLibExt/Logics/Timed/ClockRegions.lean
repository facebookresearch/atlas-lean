/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Clock regions

Interval classes and signature interface for the region construction of
R. Alur and D. L. Dill, "A theory of timed automata", Theoretical
Computer Science 126 (1994) 183-235.

Time is modeled by the nonnegative reals (Section 3.1); a clock
interpretation assigns a real value to each clock (Section 3.3).

Main definitions: `ClockInterp`, `intvClass`, `regionEquiv`, `Region`.
Main results: the equivalence with `sigEquiv`, agreement on atomic
constraints with natural constants up to the ceiling, finiteness of
regions for a finite set of clocks, and the Lemma 4.5 bound.
References: Alur-Dill, TCS 126 (1994) 183-235.
-/

@[expose] public section

namespace Cslib.Timed

universe u

/-- Clock interpretations over `X`: functions assigning a nonnegative
real value to each clock (time domain and interpretations of
Sections 3.1 and 3.3). -/
def ClockInterp (X : Type u) : Type u := { v : X → ℝ // ∀ x, 0 ≤ v x }

/-- Interval class of a clock value against a ceiling: at a natural
number, strictly inside a unit interval, or above the ceiling. -/
inductive IntvClass : Type
  | atNat : ℕ → IntvClass
  | openIvl : ℕ → IntvClass
  | above : IntvClass
  deriving DecidableEq

open Classical in
/-- Total classifier of a value against ceiling `m`. Correct on
nonnegative inputs; values on negative inputs are unconstrained. -/
noncomputable def intvClass (m : ℕ) (t : ℝ) : IntvClass :=
  if (m : ℝ) < t then .above
  else if t = (Nat.floor t : ℝ) then .atNat (Nat.floor t)
  else .openIvl (Nat.floor t)

open Classical in
theorem intvClass_atNat (m d : ℕ) (t : ℝ) :
    intvClass m t = .atNat d ↔ t = (d : ℝ) ∧ d ≤ m := by
  by_cases h : (m : ℝ) < t
  · have hval : intvClass m t = .above := by
      unfold intvClass
      rw [ite_eq_left h]
    rw [hval]
    constructor
    · intro hcon
      simp at hcon
    · rintro ⟨hteq, hdm⟩
      rw [hteq, Nat.cast_lt] at h
      omega
  · by_cases h2 : t = (Nat.floor t : ℝ)
    · have hval : intvClass m t = .atNat (Nat.floor t) := by
        unfold intvClass
        rw [ite_eq_right h, ite_eq_left h2]
      rw [hval]
      constructor
      · intro hcon
        simp only [IntvClass.atNat.injEq] at hcon
        constructor
        · rw [h2, hcon]
        · have hle : t ≤ (m : ℝ) := not_lt.mp h
          have hcast : (d : ℝ) ≤ (m : ℝ) := by
            rw [← hcon, ← h2]
            exact hle
          exact Nat.cast_le.mp hcast
      · rintro ⟨hteq, hdm⟩
        have hfloor : Nat.floor t = d := by
          rw [hteq, Nat.floor_natCast]
        rw [hfloor]
    · have hval : intvClass m t = .openIvl (Nat.floor t) := by
        unfold intvClass
        rw [ite_eq_right h, ite_eq_right h2]
      rw [hval]
      constructor
      · intro hcon
        simp at hcon
      · rintro ⟨hteq, hdm⟩
        have hcon : t = (Nat.floor t : ℝ) := by
          rw [hteq, Nat.floor_natCast]
        exact (h2 hcon).elim

open Classical in
theorem intvClass_openIvl (m d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    intvClass m t = .openIvl d ↔
      (d : ℝ) < t ∧ t < (d : ℝ) + 1 ∧ d < m := by
  by_cases h : (m : ℝ) < t
  · have hval : intvClass m t = .above := by
      unfold intvClass
      rw [ite_eq_left h]
    rw [hval]
    constructor
    · intro hcon
      simp at hcon
    · rintro ⟨hlt, hgt, hdm⟩
      have hdm1 : d + 1 ≤ m := hdm
      have h2 : ((d + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hdm1
      rw [Nat.cast_add, Nat.cast_one] at h2
      have hlt2 : t < t :=
        lt_of_lt_of_le hgt (le_trans h2 (le_of_lt h))
      exact (lt_irrefl t hlt2).elim
  · by_cases h2 : t = (Nat.floor t : ℝ)
    · have hval : intvClass m t = .atNat (Nat.floor t) := by
        unfold intvClass
        rw [ite_eq_right h, ite_eq_left h2]
      rw [hval]
      constructor
      · intro hcon
        simp at hcon
      · rintro ⟨hlt, hgt, hdm⟩
        rw [h2, Nat.cast_lt] at hlt
        rw [h2, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_lt] at hgt
        omega
    · have hval : intvClass m t = .openIvl (Nat.floor t) := by
        unfold intvClass
        rw [ite_eq_right h, ite_eq_right h2]
      rw [hval]
      constructor
      · intro hcon
        simp only [IntvClass.openIvl.injEq] at hcon
        obtain ⟨hle, hgt⟩ := (Nat.floor_eq_iff ht).mp hcon
        have hlt : (d : ℝ) < t := by
          apply lt_of_le_of_ne hle
          intro heq
          apply h2
          rw [heq.symm, Nat.floor_natCast]
        have hle_m : t ≤ (m : ℝ) := not_lt.mp h
        have hdm : d < m := by
          have hdm_le : d ≤ m := Nat.cast_le.mp (le_trans hle hle_m)
          apply lt_of_le_of_ne hdm_le
          intro hdm_eq
          apply h2
          have hteq : t = (d : ℝ) :=
            le_antisymm (by rw [hdm_eq]; exact hle_m) hle
          rw [hteq, Nat.floor_natCast]
        exact ⟨hlt, hgt, hdm⟩
      · rintro ⟨hlt, hgt, hdm⟩
        have hfloor : Nat.floor t = d := by
          rw [Nat.floor_eq_iff ht]
          exact ⟨le_of_lt hlt, hgt⟩
        rw [hfloor]

open Classical in
theorem intvClass_above (m : ℕ) (t : ℝ) :
    intvClass m t = .above ↔ (m : ℝ) < t := by
  by_cases h : (m : ℝ) < t
  · have hval : intvClass m t = .above := by
      unfold intvClass
      rw [ite_eq_left h]
    rw [hval]
    exact iff_of_true rfl h
  · by_cases h2 : t = (Nat.floor t : ℝ)
    · have hval : intvClass m t = .atNat (Nat.floor t) := by
        unfold intvClass
        rw [ite_eq_right h, ite_eq_left h2]
      rw [hval]
      exact iff_of_false (by simp) h
    · have hval : intvClass m t = .openIvl (Nat.floor t) := by
        unfold intvClass
        rw [ite_eq_right h, ite_eq_right h2]
      rw [hval]
      exact iff_of_false (by simp) h

/-- Signature equivalence: same interval class at every clock, with
fractional-part `≤` comparisons agreeing. Comparisons are recorded
only between open-interval clocks. -/
def sigEquiv {X : Type u} (c : X → ℕ) (v w : ClockInterp X) : Prop :=
  (∀ x, intvClass (c x) (v.1 x) = intvClass (c x) (w.1 x)) ∧
  ∀ x y d1 d2, intvClass (c x) (v.1 x) = .openIvl d1 →
    intvClass (c y) (v.1 y) = .openIvl d2 →
    (Int.fract (v.1 x) ≤ Int.fract (v.1 y) ↔
      Int.fract (w.1 x) ≤ Int.fract (w.1 y))

theorem sigEquiv_equivalence {X : Type u} (c : X → ℕ) :
    Equivalence (sigEquiv c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    constructor
    · intro x
      rfl
    · intro x y d1 d2 _ _
      exact Iff.rfl
  · intro v w h
    obtain ⟨hcls, hfr⟩ := h
    constructor
    · intro x
      exact (hcls x).symm
    · intro x y d1 d2 hx hy
      have hxv : intvClass (c x) (v.1 x) = .openIvl d1 := by
        rw [hcls x]
        exact hx
      have hyv : intvClass (c y) (v.1 y) = .openIvl d2 := by
        rw [hcls y]
        exact hy
      exact (hfr x y d1 d2 hxv hyv).symm
  · intro v w u h1 h2
    obtain ⟨hcls1, hfr1⟩ := h1
    obtain ⟨hcls2, hfr2⟩ := h2
    constructor
    · intro x
      exact (hcls1 x).trans (hcls2 x)
    · intro x y d1 d2 hx hy
      have hxw : intvClass (c x) (w.1 x) = .openIvl d1 := by
        rw [← hcls1 x]
        exact hx
      have hyw : intvClass (c y) (w.1 y) = .openIvl d2 := by
        rw [← hcls1 y]
        exact hy
      exact (hfr1 x y d1 d2 hx hy).trans (hfr2 x y d1 d2 hxw hyw)

/-- Region equivalence: Definition 4.3 with each guard (`v x ≤ c x`)
asked of either interpretation. The guards as printed in
Definition 4.3 are one-sided and not symmetric. This reading is
equivalent to the description of regions after Example 4.4
(regionEquiv_iff_sigEquiv), and implies that both values lie on
the same side of each ceiling (regionEquiv_cmp_nat at `k = c x`). -/
def regionEquiv {X : Type u} (c : X → ℕ) (v w : ClockInterp X) : Prop :=
  (∀ x, Int.floor (v.1 x) = Int.floor (w.1 x) ∨
    ((c x : ℝ) < v.1 x ∧ (c x : ℝ) < w.1 x)) ∧
  (∀ x y, (v.1 x ≤ (c x : ℝ) ∨ w.1 x ≤ (c x : ℝ)) →
    (v.1 y ≤ (c y : ℝ) ∨ w.1 y ≤ (c y : ℝ)) →
    (Int.fract (v.1 x) ≤ Int.fract (v.1 y) ↔
      Int.fract (w.1 x) ≤ Int.fract (w.1 y))) ∧
  ∀ x, (v.1 x ≤ (c x : ℝ) ∨ w.1 x ≤ (c x : ℝ)) →
    (Int.fract (v.1 x) = 0 ↔ Int.fract (w.1 x) = 0)

open Classical in
/-- Agreement with the region description after Example 4.4:
`regionEquiv` coincides with `sigEquiv`. -/
theorem regionEquiv_iff_sigEquiv {X : Type u} (c : X → ℕ)
    (v w : ClockInterp X) : regionEquiv c v w ↔ sigEquiv c v w := by
  have natFloor_of_floor : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
      Int.floor s = Int.floor t → Nat.floor s = Nat.floor t := by
    intro s t _ _ h
    have h2 := congrArg Int.toNat h
    rwa [Int.floor_toNat, Int.floor_toNat] at h2
  have fract_zero_iff : ∀ {s : ℝ}, 0 ≤ s →
      (Int.fract s = 0 ↔ s = (Nat.floor s : ℝ)) := by
    intro s hs
    constructor
    · intro h0
      have hdecomp := Int.floor_add_fract s
      rw [h0, add_zero] at hdecomp
      have hnn : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs
      have hnat : Int.floor s = ((Int.floor s).toNat : ℕ) :=
        (Int.toNat_of_nonneg hnn).symm
      rw [hnat, Int.floor_toNat, Int.cast_natCast] at hdecomp
      exact hdecomp.symm
    · intro h
      rw [h]
      exact Int.fract_natCast _
  have above_contra : ∀ (m : ℕ) (s t : ℝ), 0 ≤ s → 0 ≤ t → s ≤ (m : ℝ) →
      (m : ℝ) < t → Int.floor s = Int.floor t →
      (Int.fract s = 0 ↔ Int.fract t = 0) → False := by
    intro m s t hs ht hsm htm hfl hfr
    have hnfl : Nat.floor s = Nat.floor t := natFloor_of_floor hs ht hfl
    have h1 : m ≤ Nat.floor t := Nat.le_floor (le_of_lt htm)
    have h2 : Nat.floor s ≤ m :=
      Nat.cast_le.mp (le_trans (Nat.floor_le hs) hsm)
    rw [← hnfl] at h1
    have hdm : Nat.floor s = m := le_antisymm h2 h1
    have hsm_eq : s = (m : ℝ) := le_antisymm hsm (hdm ▸ Nat.floor_le hs)
    have hfs : Int.fract s = 0 := hsm_eq.symm ▸ Int.fract_natCast m
    have hft : Int.fract t = 0 := hfr.mp hfs
    have ht_eq : t = (Nat.floor t : ℝ) := (fract_zero_iff ht).mp hft
    rw [← hnfl, hdm] at ht_eq
    rw [ht_eq] at htm
    exact lt_irrefl _ htm
  have bounded_agree : ∀ (m : ℕ) (s t : ℝ), 0 ≤ s → 0 ≤ t →
      (Int.floor s = Int.floor t ∨ ((m : ℝ) < s ∧ (m : ℝ) < t)) →
      ((s ≤ (m : ℝ) ∨ t ≤ (m : ℝ)) → (Int.fract s = 0 ↔ Int.fract t = 0)) →
      ((s ≤ (m : ℝ) ∧ t ≤ (m : ℝ)) ∨ ((m : ℝ) < s ∧ (m : ℝ) < t)) := by
    intro m s t hs ht hA hC
    by_cases hsm : s ≤ (m : ℝ) <;> by_cases htm : t ≤ (m : ℝ)
    · exact Or.inl ⟨hsm, htm⟩
    · push Not at htm
      have hfl := hA.resolve_right (fun h => not_lt.mpr hsm h.1)
      exact (above_contra m s t hs ht hsm htm hfl (hC (Or.inl hsm))).elim
    · push Not at hsm
      have hfl := hA.resolve_right (fun h => not_lt.mpr htm h.2)
      exact (above_contra m t s ht hs htm hsm hfl.symm (hC (Or.inr htm)).symm).elim
    · push Not at hsm htm
      exact Or.inr ⟨hsm, htm⟩
  have floor_of_open : ∀ {m d : ℕ} {s : ℝ}, 0 ≤ s →
      intvClass m s = .openIvl d → Int.floor s = (d : ℤ) := by
    intro m d s hs hC
    have o := (intvClass_openIvl _ _ _ hs).mp hC
    rw [Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨le_of_lt o.1, o.2.1⟩
  have fract_of_atNat : ∀ {m d : ℕ} {s : ℝ}, 0 ≤ s →
      intvClass m s = .atNat d → Int.fract s = 0 := by
    intro m d s hs hC
    have e := (intvClass_atNat _ _ _).mp hC
    rw [e.1]
    exact Int.fract_natCast _
  have open_ne_zero : ∀ {m d : ℕ} {s : ℝ}, 0 ≤ s →
      intvClass m s = .openIvl d → Int.fract s ≠ 0 := by
    intro m d s hs hC
    have o := (intvClass_openIvl _ _ _ hs).mp hC
    intro hz
    have heq : s = (Nat.floor s : ℝ) := (fract_zero_iff hs).mp hz
    have hflr : Nat.floor s = d := by
      rw [Nat.floor_eq_iff hs]
      exact ⟨le_of_lt o.1, o.2.1⟩
    rw [hflr] at heq
    exact absurd heq (ne_of_gt o.1)
  have notAbove_of_guard : ∀ {m : ℕ} {s t : ℝ} {C : IntvClass}, 0 ≤ s → 0 ≤ t →
      intvClass m s = C → intvClass m t = C →
      (s ≤ (m : ℝ) ∨ t ≤ (m : ℝ)) → C ≠ .above := by
    intro m s t C hs ht hCs hCt hgd hCeq
    rw [hCeq] at hCs hCt
    have hvA := (intvClass_above _ _).mp hCs
    have hwA := (intvClass_above _ _).mp hCt
    rcases hgd with h | h
    · exact absurd h (not_le.mpr hvA)
    · exact absurd h (not_le.mpr hwA)
  have le_of_open : ∀ {m d : ℕ} {s : ℝ}, 0 ≤ s →
      intvClass m s = .openIvl d → s ≤ (m : ℝ) := by
    intro m d s hs hC
    have o := (intvClass_openIvl _ _ _ hs).mp hC
    have hdm1 : d + 1 ≤ m := o.2.2
    have hle : ((d + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hdm1
    rw [Nat.cast_add, Nat.cast_one] at hle
    exact le_of_lt (lt_of_lt_of_le o.2.1 hle)
  rw [regionEquiv, sigEquiv]
  constructor
  · rintro ⟨hA, hB, hC⟩
    constructor
    · intro x
      have hs : 0 ≤ v.1 x := v.2 x
      have ht : 0 ≤ w.1 x := w.2 x
      have hb := bounded_agree (c x) (v.1 x) (w.1 x) hs ht (hA x) (hC x)
      rcases hb with ⟨hsm, htm⟩ | ⟨hsm, htm⟩
      · have hfl : Int.floor (v.1 x) = Int.floor (w.1 x) :=
          (hA x).resolve_right (fun h => not_lt.mpr hsm h.1)
        have hnfl : Nat.floor (v.1 x) = Nat.floor (w.1 x) :=
          natFloor_of_floor hs ht hfl
        have hfr : Int.fract (v.1 x) = 0 ↔ Int.fract (w.1 x) = 0 :=
          hC x (Or.inl hsm)
        have hnat : (v.1 x = (Nat.floor (v.1 x) : ℝ)) ↔
            (w.1 x = (Nat.floor (w.1 x) : ℝ)) :=
          (fract_zero_iff hs).symm.trans (hfr.trans (fract_zero_iff ht))
        unfold intvClass
        rw [ite_eq_right (not_lt.mpr hsm), ite_eq_right (not_lt.mpr htm)]
        by_cases hnv : v.1 x = (Nat.floor (v.1 x) : ℝ)
        · have hnw : w.1 x = (Nat.floor (w.1 x) : ℝ) := hnat.mp hnv
          rw [ite_eq_left hnv, ite_eq_left hnw, hnfl]
        · have hnw : ¬ w.1 x = (Nat.floor (w.1 x) : ℝ) :=
            fun h => hnv (hnat.mpr h)
          rw [ite_eq_right hnv, ite_eq_right hnw, hnfl]
      · rw [(intvClass_above _ _).mpr hsm, (intvClass_above _ _).mpr htm]
    · intro x y d1 d2 hx hy
      exact hB x y (Or.inl (le_of_open (v.2 x) hx))
        (Or.inl (le_of_open (v.2 y) hy))
  · rintro ⟨hcls, hfr⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have hcx := hcls x
      obtain ⟨C, hC⟩ : ∃ C, intvClass (c x) (v.1 x) = C := ⟨_, rfl⟩
      have hCw : intvClass (c x) (w.1 x) = C := hcx.symm.trans hC
      cases C with
      | atNat d =>
        have hv := (intvClass_atNat _ _ _).mp hC
        have hw := (intvClass_atNat _ _ _).mp hCw
        left
        rw [hv.1, hw.1]
      | openIvl d =>
        left
        rw [floor_of_open (v.2 x) hC, floor_of_open (w.2 x) hCw]
      | above =>
        have hv := (intvClass_above _ _).mp hC
        have hw := (intvClass_above _ _).mp hCw
        exact Or.inr ⟨hv, hw⟩
    · intro x y gx gy
      obtain ⟨Cx, hCx⟩ : ∃ C, intvClass (c x) (v.1 x) = C := ⟨_, rfl⟩
      obtain ⟨Cy, hCy⟩ : ∃ C, intvClass (c y) (v.1 y) = C := ⟨_, rfl⟩
      have hCxw : intvClass (c x) (w.1 x) = Cx := (hcls x).symm.trans hCx
      have hCyw : intvClass (c y) (w.1 y) = Cy := (hcls y).symm.trans hCy
      have nxA : Cx ≠ .above := notAbove_of_guard (v.2 x) (w.2 x) hCx hCxw gx
      have nyA : Cy ≠ .above := notAbove_of_guard (v.2 y) (w.2 y) hCy hCyw gy
      cases Cx with
      | above => exact absurd rfl nxA
      | atNat d1 =>
        cases Cy with
        | above => exact absurd rfl nyA
        | atNat d2 =>
          rw [fract_of_atNat (v.2 x) hCx, fract_of_atNat (v.2 y) hCy,
            fract_of_atNat (w.2 x) hCxw, fract_of_atNat (w.2 y) hCyw]
        | openIvl d2 =>
          rw [fract_of_atNat (v.2 x) hCx, fract_of_atNat (w.2 x) hCxw]
          exact iff_of_true (Int.fract_nonneg _) (Int.fract_nonneg _)
      | openIvl d1 =>
        cases Cy with
        | above => exact absurd rfl nyA
        | atNat d2 =>
          rw [fract_of_atNat (v.2 y) hCy, fract_of_atNat (w.2 y) hCyw]
          have n1 := open_ne_zero (v.2 x) hCx
          have n3 := open_ne_zero (w.2 x) hCxw
          exact iff_of_false (not_le.mpr (lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm n1)))
            (not_le.mpr (lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm n3)))
        | openIvl d2 => exact hfr x y d1 d2 hCx hCy
    · intro x gx
      obtain ⟨C, hC⟩ : ∃ C, intvClass (c x) (v.1 x) = C := ⟨_, rfl⟩
      have hCw : intvClass (c x) (w.1 x) = C := (hcls x).symm.trans hC
      cases C with
      | above =>
        have hvA := (intvClass_above _ _).mp hC
        have hwA := (intvClass_above _ _).mp hCw
        rcases gx with h | h
        · exact absurd h (not_le.mpr hvA)
        · exact absurd h (not_le.mpr hwA)
      | atNat d =>
        exact iff_of_true (fract_of_atNat (v.2 x) hC) (fract_of_atNat (w.2 x) hCw)
      | openIvl d =>
        exact iff_of_false (open_ne_zero (v.2 x) hC) (open_ne_zero (w.2 x) hCw)

/-- Region equivalence is an equivalence relation. -/
theorem regionEquiv_equivalence {X : Type u} (c : X → ℕ) :
    Equivalence (regionEquiv c) := by
  have hs := sigEquiv_equivalence c
  have e := regionEquiv_iff_sigEquiv c
  exact ⟨fun v => (e v v).mpr (hs.refl v),
    fun h => (e _ _).mpr (hs.symm ((e _ _).mp h)),
    fun h1 h2 => (e _ _).mpr (hs.trans ((e _ _).mp h1) ((e _ _).mp h2))⟩

/-- Regions as a setoid: clock interpretations identified by
`regionEquiv`. -/
def regionSetoid (X : Type u) (c : X → ℕ) : Setoid (ClockInterp X) :=
  ⟨regionEquiv c, regionEquiv_equivalence c⟩

/-- Regions: the quotient of clock interpretations by `regionEquiv`. -/
def Region (X : Type u) (c : X → ℕ) : Type u := Quotient (regionSetoid X c)

/-- Remark after Example 4.4: for every natural number `k ≤ c x`,
region-equivalent interpretations agree on comparisons of clock `x` with `k`. -/
theorem regionEquiv_cmp_nat {X : Type u} (x : X) (k : ℕ) {c : X → ℕ}
    {v w : ClockInterp X} (h : regionEquiv c v w) (hkm : k ≤ c x) :
    ((v.1 x ≤ (k : ℝ) ↔ w.1 x ≤ (k : ℝ)) ∧
      ((k : ℝ) ≤ v.1 x ↔ (k : ℝ) ≤ w.1 x) ∧
      (v.1 x < (k : ℝ) ↔ w.1 x < (k : ℝ)) ∧
      ((k : ℝ) < v.1 x ↔ (k : ℝ) < w.1 x) ∧
      (v.1 x = (k : ℝ) ↔ w.1 x = (k : ℝ))) := by
  have hcls := ((regionEquiv_iff_sigEquiv c v w).mp h).1 x
  have hs : 0 ≤ v.1 x := v.2 x
  have ht : 0 ≤ w.1 x := w.2 x
  obtain ⟨C, hC⟩ : ∃ C, intvClass (c x) (v.1 x) = C := ⟨_, rfl⟩
  have hCw : intvClass (c x) (w.1 x) = C := hcls.symm.trans hC
  cases C with
  | atNat d =>
    have hv := (intvClass_atNat _ _ _).mp hC
    have hw := (intvClass_atNat _ _ _).mp hCw
    rw [hv.1, hw.1]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  | openIvl d =>
    have hv := (intvClass_openIvl _ _ _ hs).mp hC
    have hw := (intvClass_openIvl _ _ _ ht).mp hCw
    obtain ⟨hltv, hgtv, -⟩ := hv
    obtain ⟨hltw, hgtw, -⟩ := hw
    have cmp : ∀ {s : ℝ}, 0 ≤ s → (d : ℝ) < s → s < (d : ℝ) + 1 →
        ((s ≤ (k : ℝ) ↔ d < k) ∧ ((k : ℝ) ≤ s ↔ k ≤ d) ∧
          (s < (k : ℝ) ↔ d < k) ∧ ((k : ℝ) < s ↔ k ≤ d) ∧
          ((s = (k : ℝ)) ↔ False)) := by
      intro s hs0 hlt hgt
      have hF : Nat.floor s = d := by
        rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg d) (le_of_lt hlt))]
        exact ⟨le_of_lt hlt, hgt⟩
      have elt : s < (k : ℝ) ↔ d < k := by rw [← Nat.floor_lt hs0, hF]
      have hne : s ≠ (k : ℝ) := by
        intro heq
        have hF2 := hF
        rw [heq, Nat.floor_natCast] at hF2
        rw [hF2] at heq
        exact absurd heq (ne_of_gt hlt)
      have ele : s ≤ (k : ℝ) ↔ d < k :=
        ⟨fun h => elt.mp (lt_of_le_of_ne h hne), fun h => le_of_lt (elt.mpr h)⟩
      have ege : (k : ℝ) ≤ s ↔ k ≤ d := by
        constructor
        · intro h
          have hle : k ≤ Nat.floor s := Nat.le_floor h
          rwa [hF] at hle
        · intro h
          exact le_trans (Nat.cast_le.mpr h) (le_of_lt hlt)
      have egt : (k : ℝ) < s ↔ k ≤ d :=
        ⟨fun h => ege.mp (le_of_lt h),
          fun h => lt_of_le_of_lt (Nat.cast_le.mpr h) hlt⟩
      exact ⟨ele, ege, elt, egt, iff_of_false hne not_false⟩
    have cv := cmp hs hltv hgtv
    have cw := cmp ht hltw hgtw
    rw [cv.1, cw.1, cv.2.1, cw.2.1, cv.2.2.1, cw.2.2.1, cv.2.2.2.1, cw.2.2.2.1,
      cv.2.2.2.2, cw.2.2.2.2]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  | above =>
    have hv := (intvClass_above _ _).mp hC
    have hw := (intvClass_above _ _).mp hCw
    have hkm' : (k : ℝ) ≤ ((c x : ℕ) : ℝ) := Nat.cast_le.mpr hkm
    have gtv : (k : ℝ) < v.1 x := lt_of_le_of_lt hkm' hv
    have gtw : (k : ℝ) < w.1 x := lt_of_le_of_lt hkm' hw
    exact ⟨iff_of_false (not_le.mpr gtv) (not_le.mpr gtw),
      iff_of_true (le_of_lt gtv) (le_of_lt gtw),
      iff_of_false (not_lt.mpr (le_of_lt gtv)) (not_lt.mpr (le_of_lt gtw)),
      iff_of_true gtv gtw,
      iff_of_false (ne_of_gt gtv) (ne_of_gt gtw)⟩

/-- Code of an interval class against ceiling `m`: `.atNat d` is `2 * d` when
`d ≤ m`; `.openIvl d` is `2 * d + 1` when `d < m`; `.above` and every
out-of-range tag are `2 * m + 1` (e.g. at ceiling `1`, `.atNat 2` and
`.openIvl 2` both code to `3`). -/
private def intvClassCode (m : ℕ) : IntvClass → Fin (2 * m + 2)
  | .atNat d => if h : d ≤ m then ⟨2 * d, by omega⟩ else ⟨2 * m + 1, by omega⟩
  | .openIvl d => if h : d < m then ⟨2 * d + 1, by omega⟩ else ⟨2 * m + 1, by omega⟩
  | .above => ⟨2 * m + 1, by omega⟩

private theorem intvClassCode_atNat (m d : ℕ) (h : d ≤ m) :
    intvClassCode m (.atNat d) = ⟨2 * d, by omega⟩ := by
  simp [intvClassCode, h]

private theorem intvClassCode_openIvl (m d : ℕ) (h : d < m) :
    intvClassCode m (.openIvl d) = ⟨2 * d + 1, by omega⟩ := by
  simp [intvClassCode, h]

private theorem intvClassCode_above (m : ℕ) :
    intvClassCode m .above = ⟨2 * m + 1, by omega⟩ := by
  simp [intvClassCode]

/-- Interval code of a clock value against ceiling `m`. -/
private noncomputable def intvCode (m : ℕ) (t : ℝ) : Fin (2 * m + 2) :=
  intvClassCode m (intvClass m t)

private theorem intvCode_eq_iff (m : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    intvCode m s = intvCode m t ↔ intvClass m s = intvClass m t := by
  constructor
  · intro hcode
    obtain ⟨Cs, hCs⟩ : ∃ C, intvClass m s = C := ⟨_, rfl⟩
    obtain ⟨Ct, hCt⟩ : ∃ C, intvClass m t = C := ⟨_, rfl⟩
    unfold intvCode at hcode
    rw [hCs, hCt] at hcode
    rw [hCs, hCt]
    cases Cs with
    | atNat d1 =>
      cases Ct with
      | atNat d2 =>
        have e1 := (intvClass_atNat m d1 s).mp hCs
        have e2 := (intvClass_atNat m d2 t).mp hCt
        rw [intvClassCode_atNat m d1 e1.2, intvClassCode_atNat m d2 e2.2] at hcode
        have h2d : 2 * d1 = 2 * d2 := congrArg Fin.val hcode
        have hd : d1 = d2 := by omega
        rw [hd]
      | openIvl d2 =>
        have e1 := (intvClass_atNat m d1 s).mp hCs
        have e2 := (intvClass_openIvl m d2 t ht).mp hCt
        rw [intvClassCode_atNat m d1 e1.2, intvClassCode_openIvl m d2 e2.2.2] at hcode
        have h2d : 2 * d1 = 2 * d2 + 1 := congrArg Fin.val hcode
        exact absurd h2d (by omega)
      | above =>
        have e1 := (intvClass_atNat m d1 s).mp hCs
        rw [intvClassCode_atNat m d1 e1.2, intvClassCode_above m] at hcode
        have h2d : 2 * d1 = 2 * m + 1 := congrArg Fin.val hcode
        exact absurd h2d (by omega)
    | openIvl d1 =>
      cases Ct with
      | atNat d2 =>
        have e1 := (intvClass_openIvl m d1 s hs).mp hCs
        have e2 := (intvClass_atNat m d2 t).mp hCt
        rw [intvClassCode_openIvl m d1 e1.2.2, intvClassCode_atNat m d2 e2.2] at hcode
        have h2d : 2 * d1 + 1 = 2 * d2 := congrArg Fin.val hcode
        exact absurd h2d (by omega)
      | openIvl d2 =>
        have e1 := (intvClass_openIvl m d1 s hs).mp hCs
        have e2 := (intvClass_openIvl m d2 t ht).mp hCt
        rw [intvClassCode_openIvl m d1 e1.2.2,
          intvClassCode_openIvl m d2 e2.2.2] at hcode
        have h2d : 2 * d1 + 1 = 2 * d2 + 1 := congrArg Fin.val hcode
        have hd : d1 = d2 := by omega
        rw [hd]
      | above =>
        have e1 := (intvClass_openIvl m d1 s hs).mp hCs
        rw [intvClassCode_openIvl m d1 e1.2.2, intvClassCode_above m] at hcode
        have h2d : 2 * d1 + 1 = 2 * m + 1 := congrArg Fin.val hcode
        exact absurd h2d (by omega)
    | above =>
      cases Ct with
      | atNat d2 =>
        have e2 := (intvClass_atNat m d2 t).mp hCt
        rw [intvClassCode_above m, intvClassCode_atNat m d2 e2.2] at hcode
        have h2d : 2 * m + 1 = 2 * d2 := congrArg Fin.val hcode
        exact absurd h2d (by omega)
      | openIvl d2 =>
        have e2 := (intvClass_openIvl m d2 t ht).mp hCt
        rw [intvClassCode_above m, intvClassCode_openIvl m d2 e2.2.2] at hcode
        have h2d : 2 * m + 1 = 2 * d2 + 1 := congrArg Fin.val hcode
        exact absurd h2d (by omega)
      | above => rfl
  · intro h
    unfold intvCode
    rw [h]

/-- Synthetic fractional value: the actual fractional part, except
`1` for clocks above their ceiling. -/
private noncomputable def synFract {X : Type u} (c : X → ℕ) (v : ClockInterp X)
    (x : X) : ℝ :=
  if intvClass (c x) (v.1 x) = .above then 1 else Int.fract (v.1 x)

private theorem synFract_atNat {X : Type u} (c : X → ℕ) (v : ClockInterp X) (x : X)
    (d : ℕ) (hx : intvClass (c x) (v.1 x) = .atNat d) :
    synFract c v x = 0 := by
  have e := (intvClass_atNat (c x) d (v.1 x)).mp hx
  unfold synFract
  rw [ite_eq_right (by rw [hx]; simp), e.1]
  exact Int.fract_natCast d

private theorem synFract_openIvl {X : Type u} (c : X → ℕ) (v : ClockInterp X) (x : X)
    (d : ℕ) (hx : intvClass (c x) (v.1 x) = .openIvl d) :
    synFract c v x = Int.fract (v.1 x) := by
  unfold synFract
  rw [ite_eq_right (by rw [hx]; simp)]

private theorem synFract_above {X : Type u} (c : X → ℕ) (v : ClockInterp X) (x : X)
    (hx : intvClass (c x) (v.1 x) = .above) : synFract c v x = 1 := by
  unfold synFract
  rw [ite_eq_left hx]

private theorem fract_ne_zero_of_openIvl {X : Type u} (c : X → ℕ) (v : ClockInterp X)
    (x : X) (d : ℕ) (hx : intvClass (c x) (v.1 x) = .openIvl d) :
    Int.fract (v.1 x) ≠ 0 := by
  have o := (intvClass_openIvl (c x) d (v.1 x) (v.2 x)).mp hx
  obtain ⟨hlt, hgt, -⟩ := o
  intro hz
  have hdecomp := Int.floor_add_fract (v.1 x)
  rw [hz, add_zero] at hdecomp
  have hnn : 0 ≤ Int.floor (v.1 x) := Int.floor_nonneg.mpr (v.2 x)
  have hnat : Int.floor (v.1 x) = ((Int.floor (v.1 x)).toNat : ℕ) :=
    (Int.toNat_of_nonneg hnn).symm
  rw [hnat, Int.floor_toNat, Int.cast_natCast] at hdecomp
  have heq : v.1 x = (Nat.floor (v.1 x) : ℝ) := hdecomp.symm
  have hflr : Nat.floor (v.1 x) = d := by
    rw [Nat.floor_eq_iff (v.2 x)]
    exact ⟨le_of_lt hlt, hgt⟩
  rw [hflr] at heq
  exact absurd heq (ne_of_gt hlt)

private theorem sigEquiv_synFract_le {X : Type u} {c : X → ℕ} {v w : ClockInterp X}
    (h : sigEquiv c v w) (x y : X) :
    synFract c v x ≤ synFract c v y ↔ synFract c w x ≤ synFract c w y := by
  obtain ⟨hcls, hfr⟩ := h
  obtain ⟨Cx, hCx⟩ : ∃ C, intvClass (c x) (v.1 x) = C := ⟨_, rfl⟩
  obtain ⟨Cy, hCy⟩ : ∃ C, intvClass (c y) (v.1 y) = C := ⟨_, rfl⟩
  have hCxw : intvClass (c x) (w.1 x) = Cx := (hcls x).symm.trans hCx
  have hCyw : intvClass (c y) (w.1 y) = Cy := (hcls y).symm.trans hCy
  cases Cx with
  | atNat d1 =>
    cases Cy with
    | atNat d2 =>
      rw [synFract_atNat c v x d1 hCx, synFract_atNat c v y d2 hCy,
        synFract_atNat c w x d1 hCxw, synFract_atNat c w y d2 hCyw]
    | openIvl d2 =>
      rw [synFract_atNat c v x d1 hCx, synFract_openIvl c v y d2 hCy,
        synFract_atNat c w x d1 hCxw, synFract_openIvl c w y d2 hCyw]
      exact iff_of_true (Int.fract_nonneg _) (Int.fract_nonneg _)
    | above =>
      rw [synFract_atNat c v x d1 hCx, synFract_above c v y hCy,
        synFract_atNat c w x d1 hCxw, synFract_above c w y hCyw]
  | openIvl d1 =>
    cases Cy with
    | atNat d2 =>
      rw [synFract_openIvl c v x d1 hCx, synFract_atNat c v y d2 hCy,
        synFract_openIvl c w x d1 hCxw, synFract_atNat c w y d2 hCyw]
      have n1 := fract_ne_zero_of_openIvl c v x d1 hCx
      have n2 := fract_ne_zero_of_openIvl c w x d1 hCxw
      exact iff_of_false
        (not_le.mpr (lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm n1)))
        (not_le.mpr (lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm n2)))
    | openIvl d2 =>
      rw [synFract_openIvl c v x d1 hCx, synFract_openIvl c v y d2 hCy,
        synFract_openIvl c w x d1 hCxw, synFract_openIvl c w y d2 hCyw]
      exact hfr x y d1 d2 hCx hCy
    | above =>
      rw [synFract_openIvl c v x d1 hCx, synFract_above c v y hCy,
        synFract_openIvl c w x d1 hCxw, synFract_above c w y hCyw]
      exact iff_of_true (le_of_lt (Int.fract_lt_one _))
        (le_of_lt (Int.fract_lt_one _))
  | above =>
    cases Cy with
    | atNat d2 =>
      rw [synFract_above c v x hCx, synFract_atNat c v y d2 hCy,
        synFract_above c w x hCxw, synFract_atNat c w y d2 hCyw]
    | openIvl d2 =>
      rw [synFract_above c v x hCx, synFract_openIvl c v y d2 hCy,
        synFract_above c w x hCxw, synFract_openIvl c w y d2 hCyw]
      exact iff_of_false (not_le.mpr (Int.fract_lt_one _))
        (not_le.mpr (Int.fract_lt_one _))
    | above =>
      rw [synFract_above c v x hCx, synFract_above c v y hCy,
        synFract_above c w x hCxw, synFract_above c w y hCyw]

private theorem sigEquiv_synFract_eq {X : Type u} {c : X → ℕ} {v w : ClockInterp X}
    (h : sigEquiv c v w) (x y : X) :
    synFract c v x = synFract c v y ↔ synFract c w x = synFract c w y := by
  obtain ⟨hcls, hfr⟩ := h
  obtain ⟨Cx, hCx⟩ : ∃ C, intvClass (c x) (v.1 x) = C := ⟨_, rfl⟩
  obtain ⟨Cy, hCy⟩ : ∃ C, intvClass (c y) (v.1 y) = C := ⟨_, rfl⟩
  have hCxw : intvClass (c x) (w.1 x) = Cx := (hcls x).symm.trans hCx
  have hCyw : intvClass (c y) (w.1 y) = Cy := (hcls y).symm.trans hCy
  cases Cx with
  | atNat d1 =>
    cases Cy with
    | atNat d2 =>
      rw [synFract_atNat c v x d1 hCx, synFract_atNat c v y d2 hCy,
        synFract_atNat c w x d1 hCxw, synFract_atNat c w y d2 hCyw]
    | openIvl d2 =>
      rw [synFract_atNat c v x d1 hCx, synFract_openIvl c v y d2 hCy,
        synFract_atNat c w x d1 hCxw, synFract_openIvl c w y d2 hCyw]
      have n1 := fract_ne_zero_of_openIvl c v y d2 hCy
      have n2 := fract_ne_zero_of_openIvl c w y d2 hCyw
      exact iff_of_false (Ne.symm n1) (Ne.symm n2)
    | above =>
      rw [synFract_atNat c v x d1 hCx, synFract_above c v y hCy,
        synFract_atNat c w x d1 hCxw, synFract_above c w y hCyw]
  | openIvl d1 =>
    cases Cy with
    | atNat d2 =>
      rw [synFract_openIvl c v x d1 hCx, synFract_atNat c v y d2 hCy,
        synFract_openIvl c w x d1 hCxw, synFract_atNat c w y d2 hCyw]
      have n1 := fract_ne_zero_of_openIvl c v x d1 hCx
      have n2 := fract_ne_zero_of_openIvl c w x d1 hCxw
      exact iff_of_false n1 n2
    | openIvl d2 =>
      rw [synFract_openIvl c v x d1 hCx, synFract_openIvl c v y d2 hCy,
        synFract_openIvl c w x d1 hCxw, synFract_openIvl c w y d2 hCyw]
      have h1 := hfr x y d1 d2 hCx hCy
      have h2 := hfr y x d2 d1 hCy hCx
      simp only [le_antisymm_iff, h1, h2]
    | above =>
      rw [synFract_openIvl c v x d1 hCx, synFract_above c v y hCy,
        synFract_openIvl c w x d1 hCxw, synFract_above c w y hCyw]
      exact iff_of_false (ne_of_lt (Int.fract_lt_one _))
        (ne_of_lt (Int.fract_lt_one _))
  | above =>
    cases Cy with
    | atNat d2 =>
      rw [synFract_above c v x hCx, synFract_atNat c v y d2 hCy,
        synFract_above c w x hCxw, synFract_atNat c w y d2 hCyw]
    | openIvl d2 =>
      rw [synFract_above c v x hCx, synFract_openIvl c v y d2 hCy,
        synFract_above c w x hCxw, synFract_openIvl c w y d2 hCyw]
      exact iff_of_false (ne_of_gt (Int.fract_lt_one _))
        (ne_of_gt (Int.fract_lt_one _))
    | above =>
      rw [synFract_above c v x hCx, synFract_above c v y hCy,
        synFract_above c w x hCxw, synFract_above c w y hCyw]

private theorem sigEquiv_synFract_lt {X : Type u} {c : X → ℕ} {v w : ClockInterp X}
    (h : sigEquiv c v w) (x y : X) :
    synFract c v x < synFract c v y ↔ synFract c w x < synFract c w y := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  exact and_congr (sigEquiv_synFract_le h x y)
    (not_congr (sigEquiv_synFract_eq h x y))

/-- Lexicographic sort key of a clock: synthetic fraction, then
enumeration index to break ties. -/
private noncomputable def sortKey {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) (x : X) : Lex (ℝ × Fin (Fintype.card X)) :=
  toLex (synFract c v x, Fintype.equivFin X x)

private theorem sortKey_injective {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) : Function.Injective (sortKey c v) := by
  intro x y h
  have h2 := toLex_inj.mp h
  have h3 : Fintype.equivFin X x = Fintype.equivFin X y :=
    congrArg Prod.snd h2
  exact (Fintype.equivFin X).injective h3

private theorem sigEquiv_sortKey_lt {X : Type u} [Fintype X] {c : X → ℕ}
    {v w : ClockInterp X} (h : sigEquiv c v w) (x y : X) :
    sortKey c v x < sortKey c v y ↔ sortKey c w x < sortKey c w y := by
  simp only [sortKey, Prod.Lex.toLex_lt_toLex, sigEquiv_synFract_lt h,
    sigEquiv_synFract_eq h]

open Classical in
private theorem card_filter_key_lt {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) (x : X) :
    (Finset.univ.filter (fun y => sortKey c v y < sortKey c v x)).card <
      Fintype.card X := by
  have hss : Finset.univ.filter (fun y => sortKey c v y < sortKey c v x) ⊂
      Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨x, Finset.mem_univ x, by simp⟩
  have h := Finset.card_lt_card hss
  rwa [Finset.card_univ] at h

/-- Rank of a clock: number of clocks with smaller sort key. -/
private noncomputable def clockRank {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) (x : X) : Fin (Fintype.card X) :=
  ⟨_, card_filter_key_lt c v x⟩

open Classical in
private theorem clockRank_lt_of_key_lt {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) (x y : X) (h : sortKey c v x < sortKey c v y) :
    clockRank c v x < clockRank c v y := by
  have hss : Finset.univ.filter (fun z => sortKey c v z < sortKey c v x) ⊂
      Finset.univ.filter (fun z => sortKey c v z < sortKey c v y) := by
    have hsub : Finset.univ.filter (fun z => sortKey c v z < sortKey c v x) ⊆
        Finset.univ.filter (fun z => sortKey c v z < sortKey c v y) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact lt_trans hz h
    rw [Finset.ssubset_iff_of_subset hsub]
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩, by simp⟩
  have hcard := Finset.card_lt_card hss
  rw [clockRank, clockRank]
  exact Fin.mk_lt_mk.mpr hcard

private theorem clockRank_injective {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) : Function.Injective (clockRank c v) := by
  intro x y h
  rcases lt_trichotomy (sortKey c v x) (sortKey c v y) with hlt | heq | hgt
  · have hlt' := clockRank_lt_of_key_lt c v x y hlt
    rw [h] at hlt'
    exact (lt_irrefl _ hlt').elim
  · exact sortKey_injective c v heq
  · have hgt' := clockRank_lt_of_key_lt c v y x hgt
    rw [h] at hgt'
    exact (lt_irrefl _ hgt').elim

private theorem clockRank_bijective {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) : Function.Bijective (clockRank c v) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨clockRank_injective c v, by rw [Fintype.card_fin]⟩

/-- Sorted enumeration of clocks by their sort keys. -/
private noncomputable def clockEnum {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) : Fin (Fintype.card X) ≃ X :=
  (Equiv.ofBijective (clockRank c v) (clockRank_bijective c v)).symm

private theorem clockRank_enum {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) (i : Fin (Fintype.card X)) :
    clockRank c v (clockEnum c v i) = i := by
  unfold clockEnum
  exact Equiv.ofBijective_apply_symm_apply _ _ i

private theorem clockEnum_key_strictMono {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) :
    StrictMono (fun i => sortKey c v (clockEnum c v i)) := by
  intro i j hij
  have hri := clockRank_enum c v i
  have hrj := clockRank_enum c v j
  rcases lt_trichotomy (sortKey c v (clockEnum c v i))
      (sortKey c v (clockEnum c v j)) with h | h | h
  · exact h
  · exfalso
    have hxy : clockEnum c v i = clockEnum c v j := sortKey_injective c v h
    have hcon : clockRank c v (clockEnum c v i) =
        clockRank c v (clockEnum c v j) := by rw [hxy]
    rw [hri, hrj] at hcon
    exact (ne_of_lt hij) hcon
  · exfalso
    have hlt := clockRank_lt_of_key_lt c v _ _ h
    rw [hri, hrj] at hlt
    exact (not_lt.mpr (le_of_lt hij)) hlt

private theorem clockEnum_syn_le {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) (i j : Fin (Fintype.card X)) (h : i ≤ j) :
    synFract c v (clockEnum c v i) ≤ synFract c v (clockEnum c v j) := by
  have hmono := (clockEnum_key_strictMono c v).monotone h
  exact Prod.Lex.monotone_fst _ _ hmono

/-- Adjacent tie bits of the sorted enumeration: position `0` is `false`; each
successor records equality of the adjacent synthetic (`synFract`) values, so
all above-ceiling clocks tie with each other (e.g. at ceiling `0`, readings
`5 / 4` and `7 / 4` both have synthetic value `1` though their actual
fractional parts `1 / 4` and `3 / 4` differ). -/
private noncomputable def tieBits {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) (i : Fin (Fintype.card X)) : Bool :=
  if i.val = 0 then false
  else decide (synFract c v (clockEnum c v i) =
    synFract c v (clockEnum c v ⟨i.val - 1, by have := i.isLt; omega⟩))

private theorem tieBits_succ_eq {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) (k : ℕ) (h : k + 1 < Fintype.card X) :
    tieBits c v ⟨k + 1, h⟩ = true ↔
      synFract c v (clockEnum c v ⟨k + 1, h⟩) =
        synFract c v (clockEnum c v ⟨k, by omega⟩) := by
  have hne : ¬ (⟨k + 1, h⟩ : Fin (Fintype.card X)).val = 0 := by simp
  unfold tieBits
  rw [ite_eq_right hne]
  exact ⟨fun h' => of_decide_eq_true h', fun h' => decide_eq_true h'⟩

private theorem tieChain_aux {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) : ∀ (b a : ℕ) (hb : b < Fintype.card X)
    (ha : a < Fintype.card X) (_hab : a ≤ b),
    (∀ (k : ℕ) (_hk1 : a < k) (_hk2 : k ≤ b) (hkn : k < Fintype.card X),
      tieBits c v ⟨k, hkn⟩ = true) →
    synFract c v (clockEnum c v ⟨a, ha⟩) =
      synFract c v (clockEnum c v ⟨b, hb⟩) := by
  intro b
  induction b with
  | zero =>
    intro a hb ha hab hties
    have ha0 : a = 0 := by omega
    subst ha0
    rfl
  | succ b ih =>
    intro a hb ha hab hties
    by_cases heq : a = b + 1
    · subst heq
      rfl
    · have hab' : a ≤ b := by omega
      have hb' : b < Fintype.card X := by omega
      have hlow := ih a hb' ha hab'
        (fun k hk1 hk2 hkn => hties k hk1 (by omega) hkn)
      have htie := hties (b + 1) (by omega) (by omega) hb
      have hss := (tieBits_succ_eq c v b hb).mp htie
      exact hlow.trans hss.symm

private theorem tieChain_eq {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) (i j : Fin (Fintype.card X)) (hji : j ≤ i)
    (ht : ∀ k : Fin (Fintype.card X), j < k → k ≤ i →
      tieBits c v k = true) :
    synFract c v (clockEnum c v i) = synFract c v (clockEnum c v j) := by
  have hab : j.val ≤ i.val := Fin.mk_le_mk.mp hji
  have hmain := tieChain_aux c v i.val j.val i.isLt j.isLt hab
    (fun k hk1 hk2 hkn => ht ⟨k, hkn⟩ (Fin.mk_lt_mk.mpr hk1)
      (Fin.mk_le_mk.mpr hk2))
  exact hmain.symm

private theorem syn_le_iff_tieChain {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) (i j : Fin (Fintype.card X)) :
    synFract c v (clockEnum c v i) ≤ synFract c v (clockEnum c v j) ↔
      (i ≤ j ∨ (j < i ∧ ∀ k : Fin (Fintype.card X), j < k → k ≤ i →
        tieBits c v k = true)) := by
  constructor
  · intro hle
    by_cases hij : i ≤ j
    · exact Or.inl hij
    · refine Or.inr ⟨lt_of_not_ge hij, ?_⟩
      intro k hjk hki
      have h1 : synFract c v (clockEnum c v j) ≤
          synFract c v (clockEnum c v ⟨k.val - 1, by have := k.isLt; omega⟩) := by
        apply clockEnum_syn_le
        exact Fin.mk_le_mk.mpr (by have := Fin.mk_lt_mk.mp hjk; omega)
      have h2 : synFract c v (clockEnum c v ⟨k.val - 1, by have := k.isLt; omega⟩) ≤
          synFract c v (clockEnum c v k) := by
        apply clockEnum_syn_le
        exact Fin.mk_le_mk.mpr (Nat.sub_le _ _)
      have h3 : synFract c v (clockEnum c v k) ≤
          synFract c v (clockEnum c v i) := clockEnum_syn_le c v k i hki
      have heq : synFract c v (clockEnum c v ⟨k.val - 1, by have := k.isLt; omega⟩) =
          synFract c v (clockEnum c v k) :=
        le_antisymm h2 (le_trans h3 (le_trans hle h1))
      have hk0 : ¬ k.val = 0 := by have := Fin.mk_lt_mk.mp hjk; omega
      unfold tieBits
      rw [ite_eq_right hk0]
      exact decide_eq_true heq.symm
  · rintro (hij | ⟨hji, ht⟩)
    · exact clockEnum_syn_le c v i j hij
    · have hji' : j ≤ i := le_of_lt hji
      have heq := tieChain_eq c v i j hji' ht
      exact le_of_eq heq

/-- Finite signature code of a clock interpretation: per-clock
interval codes, sorted enumeration, and tie bits. -/
private noncomputable def sigCode {X : Type u} [Fintype X] (c : X → ℕ)
    (v : ClockInterp X) :
    (∀ x, Fin (2 * c x + 2)) × (Fin (Fintype.card X) ≃ X) ×
      (Fin (Fintype.card X) → Bool) :=
  ((fun x => intvCode (c x) (v.1 x)), clockEnum c v, tieBits c v)

open Classical in
private theorem sigEquiv_clockRank_eq {X : Type u} [Fintype X] {c : X → ℕ}
    {v w : ClockInterp X} (h : sigEquiv c v w) :
    clockRank c v = clockRank c w := by
  funext x
  have hfil : Finset.univ.filter (fun y => sortKey c v y < sortKey c v x) =
      Finset.univ.filter (fun y => sortKey c w y < sortKey c w x) := by
    apply Finset.filter_congr
    intro y _
    exact sigEquiv_sortKey_lt h y x
  have hcard := congrArg Finset.card hfil
  have hval : (clockRank c v x).val = (clockRank c w x).val := hcard
  exact Fin.val_inj.mp hval

private theorem sigEquiv_clockEnum_eq {X : Type u} [Fintype X] {c : X → ℕ}
    {v w : ClockInterp X} (h : sigEquiv c v w) :
    clockEnum c v = clockEnum c w := by
  have hrank := sigEquiv_clockRank_eq h
  unfold clockEnum
  simp only [hrank]

private theorem sigEquiv_tieBits_eq {X : Type u} [Fintype X] {c : X → ℕ}
    {v w : ClockInterp X} (h : sigEquiv c v w) :
    tieBits c v = tieBits c w := by
  have henum := sigEquiv_clockEnum_eq h
  funext i
  unfold tieBits
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0, henum]
    simp only [sigEquiv_synFract_eq h]

private theorem sigCode_eq_iff {X : Type u} [Fintype X] (c : X → ℕ)
    (v w : ClockInterp X) :
    sigCode c v = sigCode c w ↔ sigEquiv c v w := by
  constructor
  · intro hcode
    have hintv : (fun x => intvCode (c x) (v.1 x)) =
        (fun x => intvCode (c x) (w.1 x)) := congrArg Prod.fst hcode
    have henum : clockEnum c v = clockEnum c w :=
      congrArg (fun p => (p.2).1) hcode
    have hties : tieBits c v = tieBits c w :=
      congrArg (fun p => (p.2).2) hcode
    constructor
    · intro x
      have hx := congrFun hintv x
      exact (intvCode_eq_iff (c x) (v.1 x) (w.1 x) (v.2 x) (w.2 x)).mp hx
    · intro x y d1 d2 hx hy
      have hclsx := (intvCode_eq_iff (c x) (v.1 x) (w.1 x) (v.2 x)
        (w.2 x)).mp (congrFun hintv x)
      have hxw : intvClass (c x) (w.1 x) = .openIvl d1 := by
        rw [hx] at hclsx
        exact hclsx.symm
      have hclsy := (intvCode_eq_iff (c y) (v.1 y) (w.1 y) (v.2 y)
        (w.2 y)).mp (congrFun hintv y)
      have hyw : intvClass (c y) (w.1 y) = .openIvl d2 := by
        rw [hy] at hclsy
        exact hclsy.symm
      have ex : synFract c v x = Int.fract (v.1 x) :=
        synFract_openIvl c v x d1 hx
      have ey : synFract c v y = Int.fract (v.1 y) :=
        synFract_openIvl c v y d2 hy
      have exw : synFract c w x = Int.fract (w.1 x) :=
        synFract_openIvl c w x d1 hxw
      have eyw : synFract c w y = Int.fract (w.1 y) :=
        synFract_openIvl c w y d2 hyw
      rw [← ex, ← ey, ← exw, ← eyw]
      have hxx : x = clockEnum c v ((clockEnum c v).symm x) :=
        (Equiv.apply_symm_apply _ x).symm
      have hyy : y = clockEnum c v ((clockEnum c v).symm y) :=
        (Equiv.apply_symm_apply _ y).symm
      rw [hxx, hyy, syn_le_iff_tieChain c v _ _, henum,
        syn_le_iff_tieChain c w _ _, hties]
  · intro h
    have henum := sigEquiv_clockEnum_eq h
    have hties := sigEquiv_tieBits_eq h
    have hintv : (fun x => intvCode (c x) (v.1 x)) =
        (fun x => intvCode (c x) (w.1 x)) := by
      funext x
      unfold intvCode
      rw [h.1 x]
    unfold sigCode
    rw [hintv, henum, hties]

/-- Code of a region: the signature code of any representative. -/
private noncomputable def regionCode {X : Type u} [Fintype X] (c : X → ℕ) :
    Region X c →
    (∀ x, Fin (2 * c x + 2)) × (Fin (Fintype.card X) ≃ X) ×
      (Fin (Fintype.card X) → Bool) :=
  Quotient.lift (sigCode c) (fun v w h => by
    have hs : sigEquiv c v w := (regionEquiv_iff_sigEquiv c v w).mp h
    exact (sigCode_eq_iff c v w).mpr hs)

private theorem regionCode_injective {X : Type u} [Fintype X] (c : X → ℕ) :
    Function.Injective (regionCode c) := by
  intro q1 q2
  refine Quotient.inductionOn₂ q1 q2 ?_
  intro a b h
  simp only [regionCode, Quotient.lift_mk] at h
  have hs := (sigCode_eq_iff c a b).mp h
  have hr : regionEquiv c a b := (regionEquiv_iff_sigEquiv c a b).mpr hs
  exact Quotient.sound hr

/-- There are finitely many regions for a finite set of clocks. -/
instance regions_finite (X : Type u) [Finite X] (c : X → ℕ) : Finite (Region X c) := by
  let _fint := Fintype.ofFinite X
  let _deceq := Classical.decEq X
  exact Finite.of_injective (regionCode c) (regionCode_injective c)

private theorem intvCode_pi_card (X : Type u) [Fintype X] (c : X → ℕ) :
    Nat.card (∀ x, Fin (2 * c x + 2)) = ∏ x, (2 * c x + 2) := by
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun x _ => Nat.card_fin _

private theorem clockEnum_equiv_card (X : Type u) [Fintype X] :
    Nat.card (Fin (Fintype.card X) ≃ X) = (Fintype.card X).factorial := by
  classical
  rw [Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivFin X).symm, Fintype.card_fin]

private theorem tieBits_fun_card (X : Type u) [Fintype X] :
    Nat.card (Fin (Fintype.card X) → Bool) = 2 ^ Fintype.card X := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_bool]

/-- Lemma 4.5: at most `(Fintype.card X).factorial * 2 ^ Fintype.card X *
∏ x, (2 * c x + 2)` regions. -/
theorem regions_finite_index (X : Type u) [Fintype X] (c : X → ℕ) :
    Finite (Region X c) ∧ Nat.card (Region X c) ≤
      (Fintype.card X).factorial * 2 ^ Fintype.card X * ∏ x, (2 * c x + 2) := by
  refine ⟨inferInstance, ?_⟩
  calc Nat.card (Region X c)
      ≤ Nat.card ((∀ x, Fin (2 * c x + 2)) × (Fin (Fintype.card X) ≃ X) ×
        (Fin (Fintype.card X) → Bool)) :=
        Nat.card_le_card_of_injective (regionCode c)
          (regionCode_injective c)
    _ = (∏ x, (2 * c x + 2)) *
        ((Fintype.card X).factorial * 2 ^ Fintype.card X) := by
        rw [Nat.card_prod, Nat.card_prod, intvCode_pi_card X c,
          clockEnum_equiv_card X, tieBits_fun_card X]
    _ = (Fintype.card X).factorial * 2 ^ Fintype.card X *
        ∏ x, (2 * c x + 2) := by
        ring

end Cslib.Timed
