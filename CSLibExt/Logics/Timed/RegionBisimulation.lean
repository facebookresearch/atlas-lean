/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Timed.ClockRegions
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import CSLibExt.Logics.Timed.TimedAutomaton
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
Region bisimulation for the native time-abstract semantics.

Source context: Alur & Dill, *A theory of timed automata*, TCS 126 (1994).
Region representation follows Def 4.3, the guard-invariance remark after
Ex 4.4, and positive successors in the sense of Def 4.6; Lemma 4.5 is only
the finite-count bound. The theorem below is derived here for the native
separate-step semantics with bounded Boolean invariants and zero delays,
not verbatim the paper's region automaton or a delay-absorbing `U_A`.
-/

namespace Cslib
namespace Timed
namespace RegionBisimulation

@[expose] public section

/-- Finite cut interpolation: if two indexed families over a finite type
    induce the same weak order, every cut against the first family is
    matched by a cut against the second. Private helper for in-file use. -/
private theorem finite_cut_interpolation {I : Type*} [Finite I] (f g : I → ℝ)
    (hagree : ∀ i j, (f i ≤ f j ↔ g i ≤ g j)) (d : ℝ) :
    ∃ e : ℝ, ∀ i, (f i ≤ d ↔ g i ≤ e) ∧ (d ≤ f i ↔ e ≤ g i) := by
  classical
  let := Fintype.ofFinite I
  by_cases hex : ∃ i, f i = d
  · obtain ⟨i0, hi0⟩ := hex
    refine ⟨g i0, fun i => ?_⟩
    rw [← hi0]
    exact ⟨hagree i i0, hagree i0 i⟩
  · have hne : ∀ i, f i ≠ d := fun i hi => hex ⟨i, hi⟩
    have hmem : ∀ i : I,
        i ∈ Finset.univ.filter (fun i => f i < d) ∨
        i ∈ Finset.univ.filter (fun i => d < f i) := by
      intro i
      by_cases h : f i < d
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      · right
        have hle : d ≤ f i := le_of_not_gt h
        have hlt : d < f i :=
          (lt_iff_le_and_ne).mpr ⟨hle, Ne.symm (hne i)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    have memL_of : ∀ i : I,
        i ∈ Finset.univ.filter (fun i => f i < d) → f i < d := by
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have memU_of : ∀ i : I,
        i ∈ Finset.univ.filter (fun i => d < f i) → d < f i := by
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    let lo := (Finset.univ.filter (fun i => f i < d)).image g
    let hi := (Finset.univ.filter (fun i => d < f i)).image g
    have hcross : ∀ a ∈ lo, ∀ b ∈ hi, a < b := by
      intro a ha b hb
      have ha' : a ∈ (Finset.univ.filter (fun i => f i < d)).image g := ha
      have hb' : b ∈ (Finset.univ.filter (fun i => d < f i)).image g := hb
      obtain ⟨i, hiL, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨j, hjU, rfl⟩ := Finset.mem_image.mp hb'
      have hfi' : f i < d := (Finset.mem_filter.mp hiL).2
      have hfj' : d < f j := (Finset.mem_filter.mp hjU).2
      have hlt : f i < f j := lt_trans hfi' hfj'
      have hgle : g i ≤ g j := (hagree i j).mp (le_of_lt hlt)
      have hnle : ¬ f j ≤ f i := not_le.mpr hlt
      have hnge : ¬ g j ≤ g i := fun h => hnle ((hagree j i).mpr h)
      exact lt_of_not_ge hnge
    by_cases hLne : (Finset.univ.filter (fun i => f i < d)).Nonempty
    · by_cases hUne : (Finset.univ.filter (fun i => d < f i)).Nonempty
      · obtain ⟨iL, hiL⟩ := hLne
        obtain ⟨iU, hiU⟩ := hUne
        have hgLne : lo.Nonempty :=
          ⟨g iL, Finset.mem_image_of_mem g hiL⟩
        have hgUne : hi.Nonempty :=
          ⟨g iU, Finset.mem_image_of_mem g hiU⟩
        have hlmem : (lo.max' hgLne) ∈ lo :=
          Finset.max'_mem _ _
        have humem : (hi.min' hgUne) ∈ hi :=
          Finset.min'_mem _ _
        have hlt : (lo.max' hgLne) < (hi.min' hgUne) :=
          hcross _ hlmem _ humem
        refine ⟨(((lo.max' hgLne) + (hi.min' hgUne)) / 2), fun i => ?_⟩
        rcases hmem i with hl | hu
        · have hfi := memL_of i hl
          have hgi : g i ∈ lo :=
            Finset.mem_image_of_mem g hl
          have h1 : g i ≤ (lo.max' hgLne) :=
            Finset.le_max' _ _ hgi
          have h2 : g i < (((lo.max' hgLne) + (hi.min' hgUne)) / 2) := by
            linarith
          exact ⟨iff_of_true (le_of_lt hfi) (le_of_lt h2),
            iff_of_false (not_le.mpr hfi) (not_le.mpr h2)⟩
        · have hfj := memU_of i hu
          have hgj : g i ∈ hi :=
            Finset.mem_image_of_mem g hu
          have h1 : (hi.min' hgUne) ≤ g i :=
            Finset.min'_le _ _ hgj
          have h2 : (((lo.max' hgLne) + (hi.min' hgUne)) / 2) < g i := by
            linarith
          exact ⟨iff_of_false (not_le.mpr hfj) (not_le.mpr h2),
            iff_of_true (le_of_lt hfj) (le_of_lt h2)⟩
      · obtain ⟨iL, hiL⟩ := hLne
        have hgLne : lo.Nonempty :=
          ⟨g iL, Finset.mem_image_of_mem g hiL⟩
        refine ⟨((lo.max' hgLne) + 1), fun i => ?_⟩
        have hiLmem : i ∈ Finset.univ.filter (fun i => f i < d) := by
          rcases hmem i with h | h
          · exact h
          · exact absurd ⟨i, h⟩ hUne
        have hfi := memL_of i hiLmem
        have hgi : g i ∈ lo :=
          Finset.mem_image_of_mem g hiLmem
        have h1 : g i ≤ (lo.max' hgLne) :=
          Finset.le_max' _ _ hgi
        have h2 : g i < (lo.max' hgLne) + 1 := by
          linarith
        exact ⟨iff_of_true (le_of_lt hfi) (le_of_lt h2),
          iff_of_false (not_le.mpr hfi) (not_le.mpr h2)⟩
    · by_cases hUne : (Finset.univ.filter (fun i => d < f i)).Nonempty
      · obtain ⟨iU, hiU⟩ := hUne
        have hgUne : hi.Nonempty :=
          ⟨g iU, Finset.mem_image_of_mem g hiU⟩
        refine ⟨((hi.min' hgUne) - 1), fun i => ?_⟩
        have hiUmem : i ∈ Finset.univ.filter (fun i => d < f i) := by
          rcases hmem i with h | h
          · exact absurd ⟨i, h⟩ hLne
          · exact h
        have hfj := memU_of i hiUmem
        have hgj : g i ∈ hi :=
          Finset.mem_image_of_mem g hiUmem
        have h1 : (hi.min' hgUne) ≤ g i :=
          Finset.min'_le _ _ hgj
        have h2 : (hi.min' hgUne) - 1 < g i := by
          linarith
        exact ⟨iff_of_false (not_le.mpr hfj) (not_le.mpr h2),
          iff_of_true (le_of_lt hfj) (le_of_lt h2)⟩
      · refine ⟨0, fun i => ?_⟩
        rcases hmem i with h | h
        · exact False.elim (hLne ⟨i, h⟩)
        · exact False.elim (hUne ⟨i, h⟩)

/-- Guard satisfaction agrees on region-equivalent valuations once the
ceiling covers every per-clock bound of the guard. Private helper for
in-file use. -/
private theorem sat_congr_of_regionEquiv {X : Type*} [DecidableEq X]
    {c : X → ℕ} {v w : Cslib.Timed.ClockValuation X}
    (h : Cslib.Timed.regionEquiv c v w)
    (g : Cslib.Timed.ClockConstraint X) :
    (∀ x, g.bound x ≤ c x) → (g.Sat v ↔ g.Sat w) := by
  induction g with
  | tt =>
    intro _
    exact Iff.rfl
  | ff =>
    intro _
    exact Iff.rfl
  | le x z =>
    cases z with
    | ofNat n =>
      intro hb
      have hkm : n ≤ c x := by
        simpa [Cslib.Timed.ClockConstraint.bound] using hb x
      have hcmp := Cslib.Timed.regionEquiv_cmp_nat x n h hkm
      change (v.1 x ≤ (((Int.ofNat n : Int) : ℝ)) ↔
        w.1 x ≤ (((Int.ofNat n : Int) : ℝ)))
      simpa using hcmp.1
    | negSucc n =>
      intro _
      have hv : 0 ≤ v.1 x := v.2 x
      have hw : 0 ≤ w.1 x := w.2 x
      have hneg : (((Int.negSucc n : Int)) : ℝ) < 0 := by
        have h0 : Int.negSucc n < 0 := by omega
        exact_mod_cast h0
      have hvf : ¬ (v.1 x ≤ (((Int.negSucc n : Int)) : ℝ)) := by linarith
      have hwf : ¬ (w.1 x ≤ (((Int.negSucc n : Int)) : ℝ)) := by linarith
      change (v.1 x ≤ (((Int.negSucc n : Int)) : ℝ) ↔ _)
      exact iff_of_false hvf hwf
  | lt x z =>
    cases z with
    | ofNat n =>
      intro hb
      have hkm : n ≤ c x := by
        simpa [Cslib.Timed.ClockConstraint.bound] using hb x
      have hcmp := Cslib.Timed.regionEquiv_cmp_nat x n h hkm
      change (v.1 x < (((Int.ofNat n : Int) : ℝ)) ↔
        w.1 x < (((Int.ofNat n : Int) : ℝ)))
      simpa using hcmp.2.2.1
    | negSucc n =>
      intro _
      have hv : 0 ≤ v.1 x := v.2 x
      have hw : 0 ≤ w.1 x := w.2 x
      have hneg : (((Int.negSucc n : Int)) : ℝ) < 0 := by
        have h0 : Int.negSucc n < 0 := by omega
        exact_mod_cast h0
      have hvf : ¬ (v.1 x < (((Int.negSucc n : Int)) : ℝ)) := by linarith
      have hwf : ¬ (w.1 x < (((Int.negSucc n : Int)) : ℝ)) := by linarith
      change (v.1 x < (((Int.negSucc n : Int)) : ℝ) ↔ _)
      exact iff_of_false hvf hwf
  | and g h ihg ihh =>
    intro hb
    have hb1 : ∀ x, g.bound x ≤ c x :=
      fun x => le_trans (Nat.le_max_left _ _) (hb x)
    have hb2 : ∀ x, h.bound x ≤ c x :=
      fun x => le_trans (Nat.le_max_right _ _) (hb x)
    change ((Cslib.Timed.ClockConstraint.Sat v g ∧ Cslib.Timed.ClockConstraint.Sat v h) ↔ _)
    exact and_congr (ihg hb1) (ihh hb2)
  | or g h ihg ihh =>
    intro hb
    have hb1 : ∀ x, g.bound x ≤ c x :=
      fun x => le_trans (Nat.le_max_left _ _) (hb x)
    have hb2 : ∀ x, h.bound x ≤ c x :=
      fun x => le_trans (Nat.le_max_right _ _) (hb x)
    change ((Cslib.Timed.ClockConstraint.Sat v g ∨ Cslib.Timed.ClockConstraint.Sat v h) ↔ _)
    exact or_congr (ihg hb1) (ihh hb2)
  | not g ih =>
    intro hb
    have hb' : ∀ x, g.bound x ≤ c x := fun x => hb x
    change ((¬ Cslib.Timed.ClockConstraint.Sat v g) ↔ _)
    exact not_congr (ih hb')

/-- Resetting the same clocks on both sides of a region-equivalent pair
preserves region equivalence. Private helper for in-file use. -/
private theorem reset_preserves_regionEquiv {X : Type*}
    {c : X → ℕ} {v w : Cslib.Timed.ClockValuation X}
    (h : Cslib.Timed.regionEquiv c v w) (r : Set X) :
    Cslib.Timed.regionEquiv c (v.reset r) (w.reset r) := by
  classical
  have hsig := (Cslib.Timed.regionEquiv_iff_sigEquiv c v w).mp h
  obtain ⟨hcls, hfrac⟩ := hsig
  apply (Cslib.Timed.regionEquiv_iff_sigEquiv c _ _).mpr
  refine ⟨?_, ?_⟩
  · intro x
    by_cases hx : x ∈ r
    · have hv0 := Cslib.Timed.ClockValuation.reset_apply_mem v r x hx
      have hw0 := Cslib.Timed.ClockValuation.reset_apply_mem w r x hx
      rw [hv0, hw0]
    · rw [Cslib.Timed.ClockValuation.reset_apply_notMem v r x hx,
        Cslib.Timed.ClockValuation.reset_apply_notMem w r x hx]
      exact hcls x
  · intro x y d1 d2 hx hy
    have hxnr : x ∉ r := by
      by_contra hmem
      have hv0 := Cslib.Timed.ClockValuation.reset_apply_mem v r x hmem
      have hatx : Cslib.Timed.intvClass (c x) (0 : ℝ) =
          Cslib.Timed.IntvClass.atNat 0 := by
        have hmem2 :=
          (Cslib.Timed.intvClass_atNat (c x) 0 (0 : ℝ)).mpr ⟨by simp, Nat.zero_le _⟩
        simpa using hmem2
      have hne : Cslib.Timed.IntvClass.atNat 0 ≠
          Cslib.Timed.IntvClass.openIvl d1 := by simp
      exact absurd (hatx ▸ hv0 ▸ hx) hne
    have hynr : y ∉ r := by
      by_contra hmem
      have hv0 := Cslib.Timed.ClockValuation.reset_apply_mem v r y hmem
      have haty : Cslib.Timed.intvClass (c y) (0 : ℝ) =
          Cslib.Timed.IntvClass.atNat 0 := by
        have hmem2 :=
          (Cslib.Timed.intvClass_atNat (c y) 0 (0 : ℝ)).mpr ⟨by simp, Nat.zero_le _⟩
        simpa using hmem2
      have hne : Cslib.Timed.IntvClass.atNat 0 ≠
          Cslib.Timed.IntvClass.openIvl d2 := by simp
      exact absurd (haty ▸ hv0 ▸ hy) hne
    have e1 : (v.reset r).1 x = v.1 x :=
      Cslib.Timed.ClockValuation.reset_apply_notMem v r x hxnr
    have e2 : (v.reset r).1 y = v.1 y :=
      Cslib.Timed.ClockValuation.reset_apply_notMem v r y hynr
    have e3 : (w.reset r).1 x = w.1 x :=
      Cslib.Timed.ClockValuation.reset_apply_notMem w r x hxnr
    have e4 : (w.reset r).1 y = w.1 y :=
      Cslib.Timed.ClockValuation.reset_apply_notMem w r y hynr
    have hx_old : Cslib.Timed.intvClass (c x) (v.1 x) =
        Cslib.Timed.IntvClass.openIvl d1 :=
      e1 ▸ hx
    have hy_old : Cslib.Timed.intvClass (c y) (v.1 y) =
        Cslib.Timed.IntvClass.openIvl d2 :=
      e2 ▸ hy
    have hiff := hfrac x y d1 d2 hx_old hy_old
    simpa [e1, e2, e3, e4] using hiff

/-- Finite common event index for a region-equivalent pair: zero anchor
plus one entry per initially active clock and per natural bound. -/
private def EventIdx (X : Type*) [Finite X] (c : X → ℕ)
    (v : Cslib.Timed.ClockValuation X) : Type _ :=
  Option { p : (Σ x : X, Fin (c x + 1)) // v.1 p.1 ≤ (c p.1 : ℝ) }

/-- Left event times: zero at the anchor, else `k - v x`. -/
private def leftEvent {X : Type*} [Finite X] {c : X → ℕ}
    {v : Cslib.Timed.ClockValuation X} (i : EventIdx X c v) : ℝ :=
  match i with
  | none => 0
  | some ⟨⟨x, k⟩, _⟩ => (k.val : ℝ) - v.1 x

/-- Right event times on the same index universe: zero else `k - w x`. -/
private def rightEvent {X : Type*} [Finite X] {c : X → ℕ}
    {v w : Cslib.Timed.ClockValuation X} (i : EventIdx X c v) : ℝ :=
  match i with
  | none => 0
  | some ⟨⟨x, k⟩, _⟩ => (k.val : ℝ) - w.1 x

/-- Event time as integer offset minus the fractional part. -/
private theorem offset_eq_sub_fract (r : ℝ) (k : ℕ) :
    (k : ℝ) - r =
      ((((k : ℤ) - Int.floor r) : ℤ) : ℝ) - Int.fract r := by
  have hcast : ((((k : ℤ) - Int.floor r) : ℤ) : ℝ) =
      (k : ℝ) - (Int.floor r : ℝ) := by
    simp [Int.cast_sub, Int.cast_natCast]
  rw [hcast]
  have h := Int.floor_add_fract r
  linarith

/-- A strict integer gap dominates fractional parts in `[0, 1)`. -/
private theorem offset_sub_fract_lt {a b : ℤ} {fa fb : ℝ}
    (hfa0 : 0 ≤ fa) (hfb1 : fb < 1)
    (h : a < b) : (a : ℝ) - fa < (b : ℝ) - fb := by
  have hle : a + 1 ≤ b := by omega
  have hcast : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hle
  linarith

/-- With equal integer parts, the offset comparison is reversed fractions. -/
private theorem offset_sub_fract_le_eq {a b : ℤ} {fa fb : ℝ}
    (heq : (a : ℝ) = (b : ℝ)) :
    ((a : ℝ) - fa ≤ (b : ℝ) - fb ↔ fb ≤ fa) := by
  constructor <;> intro h <;> linarith

/-- Boundary order agrees on the two sides, with a shared zero anchor. -/
private theorem event_order_agree {X : Type*} [Finite X]
    {c : X → ℕ} {v w : Cslib.Timed.ClockValuation X}
    (h : Cslib.Timed.regionEquiv c v w) (i j : EventIdx X c v) :
    leftEvent i ≤ leftEvent j ↔ rightEvent (w := w) i ≤ rightEvent (w := w) j := by
  cases i with
  | none =>
    cases j with
    | none => exact Iff.rfl
    | some pj =>
      obtain ⟨⟨x, k⟩, _hmem⟩ := pj
      have hk : k.val < c x + 1 := k.2
      have hkx : k.val ≤ c x := by omega
      have hcmp := Cslib.Timed.regionEquiv_cmp_nat x k.val h hkx
      change (0 : ℝ) ≤ (k.val : ℝ) - v.1 x ↔
        (0 : ℝ) ≤ (k.val : ℝ) - w.1 x
      rw [sub_nonneg, sub_nonneg]
      exact hcmp.1
  | some pi =>
    cases j with
    | none =>
      obtain ⟨⟨x, k⟩, _hmem⟩ := pi
      have hk : k.val < c x + 1 := k.2
      have hkx : k.val ≤ c x := by omega
      have hcmp := Cslib.Timed.regionEquiv_cmp_nat x k.val h hkx
      change (k.val : ℝ) - v.1 x ≤ (0 : ℝ) ↔
        (k.val : ℝ) - w.1 x ≤ (0 : ℝ)
      rw [sub_nonpos, sub_nonpos]
      exact hcmp.2.1
    | some pj =>
      obtain ⟨⟨x, k⟩, hmx⟩ := pi
      obtain ⟨⟨y, l⟩, hmy⟩ := pj
      have hkx : k.val ≤ c x := by
        have hk : k.val < c x + 1 := k.2
        omega
      have hly : l.val ≤ c y := by
        have hl : l.val < c y + 1 := l.2
        omega
      have hwX : w.1 x ≤ (c x : ℝ) := by
        have hc := (Cslib.Timed.regionEquiv_cmp_nat x (c x) h le_rfl).1
        exact hc.mp hmx
      have hwY : w.1 y ≤ (c y : ℝ) := by
        have hc := (Cslib.Timed.regionEquiv_cmp_nat y (c y) h le_rfl).1
        exact hc.mp hmy
      have hfx : Int.floor (v.1 x) = Int.floor (w.1 x) := by
        rcases h.1 x with heq | ⟨hlt, _⟩
        · exact heq
        · exact False.elim (not_le.mpr hlt hmx)
      have hfy : Int.floor (v.1 y) = Int.floor (w.1 y) := by
        rcases h.1 y with heq | ⟨hlt, _⟩
        · exact heq
        · exact False.elim (not_le.mpr hlt hmy)
      have hfrac : Int.fract (v.1 y) ≤ Int.fract (v.1 x) ↔
          Int.fract (w.1 y) ≤ Int.fract (w.1 x) :=
        (h.2.1 y x (Or.inl hmy) (Or.inl hmx))
      have eLx : (k.val : ℝ) - v.1 x =
          ((((k.val : ℤ) - Int.floor (v.1 x)) : ℤ) : ℝ) -
            Int.fract (v.1 x) :=
        offset_eq_sub_fract _ _
      have eLy : (l.val : ℝ) - v.1 y =
          ((((l.val : ℤ) - Int.floor (v.1 y)) : ℤ) : ℝ) -
            Int.fract (v.1 y) :=
        offset_eq_sub_fract _ _
      have eRx : (k.val : ℝ) - w.1 x =
          ((((k.val : ℤ) - Int.floor (v.1 x)) : ℤ) : ℝ) -
            Int.fract (w.1 x) := by
        have h0 := offset_eq_sub_fract (w.1 x) k.val
        rw [← hfx] at h0
        exact h0
      have eRy : (l.val : ℝ) - w.1 y =
          ((((l.val : ℤ) - Int.floor (v.1 y)) : ℤ) : ℝ) -
            Int.fract (w.1 y) := by
        have h0 := offset_eq_sub_fract (w.1 y) l.val
        rw [← hfy] at h0
        exact h0
      have hfXv0 : (0 : ℝ) ≤ Int.fract (v.1 x) := Int.fract_nonneg _
      have hfXv1 : Int.fract (v.1 x) < 1 := Int.fract_lt_one _
      have hfYv0 : (0 : ℝ) ≤ Int.fract (v.1 y) := Int.fract_nonneg _
      have hfYv1 : Int.fract (v.1 y) < 1 := Int.fract_lt_one _
      have hfXw0 : (0 : ℝ) ≤ Int.fract (w.1 x) := Int.fract_nonneg _
      have hfXw1 : Int.fract (w.1 x) < 1 := Int.fract_lt_one _
      have hfYw0 : (0 : ℝ) ≤ Int.fract (w.1 y) := Int.fract_nonneg _
      have hfYw1 : Int.fract (w.1 y) < 1 := Int.fract_lt_one _
      change (k.val : ℝ) - v.1 x ≤ (l.val : ℝ) - v.1 y ↔
        (k.val : ℝ) - w.1 x ≤ (l.val : ℝ) - w.1 y
      rw [eLx, eLy, eRx, eRy]
      rcases lt_trichotomy ((k.val : ℤ) - Int.floor (v.1 x))
        ((l.val : ℤ) - Int.floor (v.1 y)) with hlt | heq | hgt
      · have hLL : ((((k.val : ℤ) - Int.floor (v.1 x)) : ℤ) : ℝ) -
            Int.fract (v.1 x) <
            ((((l.val : ℤ) - Int.floor (v.1 y)) : ℤ) : ℝ) -
              Int.fract (v.1 y) :=
          offset_sub_fract_lt hfXv0 hfYv1 hlt
        have hRR : ((((k.val : ℤ) - Int.floor (v.1 x)) : ℤ) : ℝ) -
            Int.fract (w.1 x) <
            ((((l.val : ℤ) - Int.floor (v.1 y)) : ℤ) : ℝ) -
              Int.fract (w.1 y) :=
          offset_sub_fract_lt hfXw0 hfYw1 hlt
        exact iff_of_true (le_of_lt hLL) (le_of_lt hRR)
      · have heqR : ((((k.val : ℤ) - Int.floor (v.1 x)) : ℤ) : ℝ) =
            ((((l.val : ℤ) - Int.floor (v.1 y)) : ℤ) : ℝ) := by
          exact_mod_cast heq
        have hL : ((((k.val : ℤ) - Int.floor (v.1 x)) : ℤ) : ℝ) -
            Int.fract (v.1 x) ≤
            ((((l.val : ℤ) - Int.floor (v.1 y)) : ℤ) : ℝ) -
              Int.fract (v.1 y) ↔
            Int.fract (v.1 y) ≤ Int.fract (v.1 x) :=
          offset_sub_fract_le_eq heqR
        have hR : ((((k.val : ℤ) - Int.floor (v.1 x)) : ℤ) : ℝ) -
            Int.fract (w.1 x) ≤
            ((((l.val : ℤ) - Int.floor (v.1 y)) : ℤ) : ℝ) -
              Int.fract (w.1 y) ↔
            Int.fract (w.1 y) ≤ Int.fract (w.1 x) :=
          offset_sub_fract_le_eq heqR
        rw [hL, hR]
        exact hfrac
      · have hLL : ((((l.val : ℤ) - Int.floor (v.1 y)) : ℤ) : ℝ) -
            Int.fract (v.1 y) <
            ((((k.val : ℤ) - Int.floor (v.1 x)) : ℤ) : ℝ) -
              Int.fract (v.1 x) :=
          offset_sub_fract_lt hfYv0 hfXv1 hgt
        have hRR : ((((l.val : ℤ) - Int.floor (v.1 y)) : ℤ) : ℝ) -
            Int.fract (w.1 y) <
            ((((k.val : ℤ) - Int.floor (v.1 x)) : ℤ) : ℝ) -
              Int.fract (w.1 x) :=
          offset_sub_fract_lt hfYw0 hfXw1 hgt
        exact iff_of_false (not_le.mpr hLL) (not_le.mpr hRR)

/-- Matched cut between two real delays on the shared event index. -/
private def MatchedCut {X : Type*} [Finite X] {c : X → ℕ}
    (v w : Cslib.Timed.ClockValuation X) (d e : ℝ) : Prop :=
  ∀ i : EventIdx X c v,
    (leftEvent i ≤ d ↔ rightEvent (w := w) i ≤ e) ∧
    (d ≤ leftEvent i ↔ e ≤ rightEvent (w := w) i)

/-- Threshold transfer across a matched cut: shifted valuations agree on
each natural threshold up to the ceiling. -/
private theorem shift_threshold_transfer {X : Type*} [Finite X]
    {c : X → ℕ} {v w : Cslib.Timed.ClockValuation X}
    (h : Cslib.Timed.regionEquiv c v w) {d e : NNReal}
    (hcut : MatchedCut (c := c) v w (d : ℝ) (e : ℝ))
    (x : X) (k : ℕ) (hk : k ≤ c x) :
    (((Cslib.Timed.ClockValuation.shift v d).1 x ≤ (k : ℝ) ↔
      (Cslib.Timed.ClockValuation.shift w e).1 x ≤ (k : ℝ)) ∧
    ((k : ℝ) ≤ (Cslib.Timed.ClockValuation.shift v d).1 x ↔
      (k : ℝ) ≤ (Cslib.Timed.ClockValuation.shift w e).1 x)) := by
  have eV : (Cslib.Timed.ClockValuation.shift v d).1 x = v.1 x + (d : ℝ) := rfl
  have eW : (Cslib.Timed.ClockValuation.shift w e).1 x = w.1 x + (e : ℝ) := rfl
  rw [eV, eW]
  by_cases hact : v.1 x ≤ (c x : ℝ)
  · let i : EventIdx X c v :=
      some ⟨⟨x, ⟨k, by omega⟩⟩, hact⟩
    obtain ⟨h1, h2⟩ := hcut i
    have hL : leftEvent i = (k : ℝ) - v.1 x := rfl
    have hR : rightEvent (w := w) i = (k : ℝ) - w.1 x := rfl
    rw [hL, hR] at h1 h2
    constructor
    · constructor
      · intro hh
        have hhd : (d : ℝ) ≤ (k : ℝ) - v.1 x := by linarith
        have hhe := h2.mp hhd
        linarith
      · intro hh
        have hhe : (e : ℝ) ≤ (k : ℝ) - w.1 x := by linarith
        have hhd := h2.mpr hhe
        linarith
    · constructor
      · intro hh
        have hhd : (k : ℝ) - v.1 x ≤ (d : ℝ) := by linarith
        have hhe := h1.mp hhd
        linarith
      · intro hh
        have hhe : (k : ℝ) - w.1 x ≤ (e : ℝ) := by linarith
        have hhd := h1.mpr hhe
        linarith
  · have hgt : (c x : ℝ) < v.1 x := lt_of_not_ge hact
    have hc := (Cslib.Timed.regionEquiv_cmp_nat x (c x) h le_rfl).1
    have hwle : ¬ w.1 x ≤ (c x : ℝ) := fun hle => hact (hc.mpr hle)
    have hwc : (c x : ℝ) < w.1 x := lt_of_not_ge hwle
    have hkc : (k : ℝ) ≤ (c x : ℝ) := by exact_mod_cast hk
    have hd : (0 : ℝ) ≤ (d : ℝ) := d.2
    have he : (0 : ℝ) ≤ (e : ℝ) := e.2
    constructor
    · exact iff_of_false (by linarith) (by linarith)
    · exact iff_of_true (by linarith) (by linarith)

/-- Shifted endpoints share the same interval class on both sides. -/
private theorem shift_intvClass_eq {X : Type*} [Finite X]
    {c : X → ℕ} {v w : Cslib.Timed.ClockValuation X}
    (h : Cslib.Timed.regionEquiv c v w) {d e : NNReal}
    (hcut : MatchedCut (c := c) v w (d : ℝ) (e : ℝ))
    (x : X) :
    Cslib.Timed.intvClass (c x) ((Cslib.Timed.ClockValuation.shift v d).1 x) =
    Cslib.Timed.intvClass (c x) ((Cslib.Timed.ClockValuation.shift w e).1 x) := by
  cases hcls : Cslib.Timed.intvClass (c x)
      ((Cslib.Timed.ClockValuation.shift v d).1 x) with
  | atNat k =>
    have hchar := (Cslib.Timed.intvClass_atNat (c x) k _).mp hcls
    obtain ⟨heq, hle⟩ := hchar
    have htrans := shift_threshold_transfer h hcut x k hle
    have eV : (Cslib.Timed.ClockValuation.shift v d).1 x = (k : ℝ) := heq
    have hleL : (Cslib.Timed.ClockValuation.shift v d).1 x ≤ (k : ℝ) := by
      rw [eV]
    have hgeL : (k : ℝ) ≤ (Cslib.Timed.ClockValuation.shift v d).1 x := by
      rw [eV]
    have hleR : (Cslib.Timed.ClockValuation.shift w e).1 x ≤ (k : ℝ) :=
      htrans.1.mp hleL
    have hgeR : (k : ℝ) ≤ (Cslib.Timed.ClockValuation.shift w e).1 x :=
      htrans.2.mp hgeL
    have eW : (Cslib.Timed.ClockValuation.shift w e).1 x = (k : ℝ) :=
      le_antisymm hleR hgeR
    have hR : Cslib.Timed.intvClass (c x)
          ((Cslib.Timed.ClockValuation.shift w e).1 x) =
        Cslib.Timed.IntvClass.atNat k :=
      (Cslib.Timed.intvClass_atNat (c x) k _).mpr ⟨eW, hle⟩
    exact hR.symm
  | above =>
    have hgt := (Cslib.Timed.intvClass_above (c x) _).mp hcls
    have htrans := shift_threshold_transfer h hcut x (c x) le_rfl
    have hnot : ¬ (Cslib.Timed.ClockValuation.shift w e).1 x ≤ (c x : ℝ) := by
      intro hle
      have hleL : (Cslib.Timed.ClockValuation.shift v d).1 x ≤ (c x : ℝ) :=
        htrans.1.mpr hle
      exact (not_le.mpr hgt) hleL
    have hgtR : (c x : ℝ) < (Cslib.Timed.ClockValuation.shift w e).1 x :=
      not_le.mp hnot
    have hR : Cslib.Timed.intvClass (c x)
          ((Cslib.Timed.ClockValuation.shift w e).1 x) =
        Cslib.Timed.IntvClass.above :=
      (Cslib.Timed.intvClass_above (c x) _).mpr hgtR
    exact hR.symm
  | openIvl k =>
    have hV0 : 0 ≤ (Cslib.Timed.ClockValuation.shift v d).1 x :=
      (Cslib.Timed.ClockValuation.shift v d).2 x
    have hW0 : 0 ≤ (Cslib.Timed.ClockValuation.shift w e).1 x :=
      (Cslib.Timed.ClockValuation.shift w e).2 x
    have hchar := (Cslib.Timed.intvClass_openIvl (c x) k _ hV0).mp hcls
    obtain ⟨hlt1, hlt2, hkm⟩ := hchar
    have hkle : k ≤ c x := le_of_lt hkm
    have hk1le : k + 1 ≤ c x := hkm
    have htransK := shift_threshold_transfer h hcut x k hkle
    have htransK1 := shift_threshold_transfer h hcut x (k + 1) hk1le
    have hnorm : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by simp
    have hnleL : ¬ (Cslib.Timed.ClockValuation.shift v d).1 x ≤ (k : ℝ) :=
      not_le.mpr hlt1
    have hnleR : ¬ (Cslib.Timed.ClockValuation.shift w e).1 x ≤ (k : ℝ) := by
      intro hle
      exact hnleL (htransK.1.mpr hle)
    have hltR1 : (k : ℝ) < (Cslib.Timed.ClockValuation.shift w e).1 x :=
      not_le.mp hnleR
    have hltL2' : (Cslib.Timed.ClockValuation.shift v d).1 x <
        (((k + 1 : ℕ)) : ℝ) := by
      rw [hnorm]
      exact hlt2
    have hleL2 : (Cslib.Timed.ClockValuation.shift v d).1 x ≤
        (((k + 1 : ℕ)) : ℝ) :=
      le_of_lt hltL2'
    have hleR2 : (Cslib.Timed.ClockValuation.shift w e).1 x ≤
        (((k + 1 : ℕ)) : ℝ) :=
      htransK1.1.mp hleL2
    have hngeR : ¬ (((k + 1 : ℕ)) : ℝ) ≤
        (Cslib.Timed.ClockValuation.shift w e).1 x := by
      intro hle
      have hgeL : (((k + 1 : ℕ)) : ℝ) ≤
          (Cslib.Timed.ClockValuation.shift v d).1 x :=
        htransK1.2.mpr hle
      exact (not_le.mpr hltL2') hgeL
    have hltR2' : (Cslib.Timed.ClockValuation.shift w e).1 x <
        (((k + 1 : ℕ)) : ℝ) :=
      not_le.mp hngeR
    have hltR2 : (Cslib.Timed.ClockValuation.shift w e).1 x < (k : ℝ) + 1 := by
      rw [← hnorm]
      exact hltR2'
    have hR : Cslib.Timed.intvClass (c x)
          ((Cslib.Timed.ClockValuation.shift w e).1 x) =
        Cslib.Timed.IntvClass.openIvl k :=
      (Cslib.Timed.intvClass_openIvl (c x) k _ hW0).mpr ⟨hltR1, hltR2, hkm⟩
    exact hR.symm

/-- Shifted endpoints are region-equivalent across a matched cut. -/
private theorem shift_regionEquiv {X : Type*} [Finite X]
    {c : X → ℕ} {v w : Cslib.Timed.ClockValuation X}
    (h : Cslib.Timed.regionEquiv c v w) {d e : NNReal}
    (hcut : MatchedCut (c := c) v w (d : ℝ) (e : ℝ)) :
    Cslib.Timed.regionEquiv c (Cslib.Timed.ClockValuation.shift v d)
      (Cslib.Timed.ClockValuation.shift w e) := by
  apply (Cslib.Timed.regionEquiv_iff_sigEquiv c _ _).mpr
  refine ⟨fun x => shift_intvClass_eq h hcut x, ?_⟩
  intro x y k l hx hy
  have hV0x : 0 ≤ (Cslib.Timed.ClockValuation.shift v d).1 x :=
    (Cslib.Timed.ClockValuation.shift v d).2 x
  have hV0y : 0 ≤ (Cslib.Timed.ClockValuation.shift v d).1 y :=
    (Cslib.Timed.ClockValuation.shift v d).2 y
  have hW0x : 0 ≤ (Cslib.Timed.ClockValuation.shift w e).1 x :=
    (Cslib.Timed.ClockValuation.shift w e).2 x
  have hW0y : 0 ≤ (Cslib.Timed.ClockValuation.shift w e).1 y :=
    (Cslib.Timed.ClockValuation.shift w e).2 y
  have hcharX := (Cslib.Timed.intvClass_openIvl (c x) k _ hV0x).mp hx
  have hcharY := (Cslib.Timed.intvClass_openIvl (c y) l _ hV0y).mp hy
  obtain ⟨hx1, hx2, hkmX⟩ := hcharX
  obtain ⟨hy1, hy2, hkmY⟩ := hcharY
  have hxR : Cslib.Timed.intvClass (c x)
        ((Cslib.Timed.ClockValuation.shift w e).1 x) =
      Cslib.Timed.IntvClass.openIvl k := by
    rw [← shift_intvClass_eq h hcut x]
    exact hx
  have hyR : Cslib.Timed.intvClass (c y)
        ((Cslib.Timed.ClockValuation.shift w e).1 y) =
      Cslib.Timed.IntvClass.openIvl l := by
    rw [← shift_intvClass_eq h hcut y]
    exact hy
  have hcharXW := (Cslib.Timed.intvClass_openIvl (c x) k _ hW0x).mp hxR
  have hcharYW := (Cslib.Timed.intvClass_openIvl (c y) l _ hW0y).mp hyR
  obtain ⟨hx1W, hx2W, _⟩ := hcharXW
  obtain ⟨hy1W, hy2W, _⟩ := hcharYW
  have hfloorX : Int.floor ((Cslib.Timed.ClockValuation.shift v d).1 x) =
      (k : ℤ) := by
    rw [Int.floor_eq_iff]
    rw [Int.cast_natCast]
    exact ⟨le_of_lt hx1, hx2⟩
  have hfloorY : Int.floor ((Cslib.Timed.ClockValuation.shift v d).1 y) =
      (l : ℤ) := by
    rw [Int.floor_eq_iff]
    rw [Int.cast_natCast]
    exact ⟨le_of_lt hy1, hy2⟩
  have hfloorWX : Int.floor ((Cslib.Timed.ClockValuation.shift w e).1 x) =
      (k : ℤ) := by
    rw [Int.floor_eq_iff]
    rw [Int.cast_natCast]
    exact ⟨le_of_lt hx1W, hx2W⟩
  have hfloorWY : Int.floor ((Cslib.Timed.ClockValuation.shift w e).1 y) =
      (l : ℤ) := by
    rw [Int.floor_eq_iff]
    rw [Int.cast_natCast]
    exact ⟨le_of_lt hy1W, hy2W⟩
  have hfractX : Int.fract ((Cslib.Timed.ClockValuation.shift v d).1 x) =
      (Cslib.Timed.ClockValuation.shift v d).1 x - (k : ℝ) := by
    have hfa := Int.floor_add_fract ((Cslib.Timed.ClockValuation.shift v d).1 x)
    rw [hfloorX] at hfa
    rw [Int.cast_natCast] at hfa
    apply le_antisymm <;> linarith
  have hfractY : Int.fract ((Cslib.Timed.ClockValuation.shift v d).1 y) =
      (Cslib.Timed.ClockValuation.shift v d).1 y - (l : ℝ) := by
    have hfa := Int.floor_add_fract ((Cslib.Timed.ClockValuation.shift v d).1 y)
    rw [hfloorY] at hfa
    rw [Int.cast_natCast] at hfa
    apply le_antisymm <;> linarith
  have hfractWX : Int.fract ((Cslib.Timed.ClockValuation.shift w e).1 x) =
      (Cslib.Timed.ClockValuation.shift w e).1 x - (k : ℝ) := by
    have hfa := Int.floor_add_fract ((Cslib.Timed.ClockValuation.shift w e).1 x)
    rw [hfloorWX] at hfa
    rw [Int.cast_natCast] at hfa
    apply le_antisymm <;> linarith
  have hfractWY : Int.fract ((Cslib.Timed.ClockValuation.shift w e).1 y) =
      (Cslib.Timed.ClockValuation.shift w e).1 y - (l : ℝ) := by
    have hfa := Int.floor_add_fract ((Cslib.Timed.ClockValuation.shift w e).1 y)
    rw [hfloorWY] at hfa
    rw [Int.cast_natCast] at hfa
    apply le_antisymm <;> linarith
  have eVx : (Cslib.Timed.ClockValuation.shift v d).1 x = v.1 x + (d : ℝ) := rfl
  have eVy : (Cslib.Timed.ClockValuation.shift v d).1 y = v.1 y + (d : ℝ) := rfl
  have eWx : (Cslib.Timed.ClockValuation.shift w e).1 x = w.1 x + (e : ℝ) := rfl
  have eWy : (Cslib.Timed.ClockValuation.shift w e).1 y = w.1 y + (e : ℝ) := rfl
  have hfX' : Int.fract ((Cslib.Timed.ClockValuation.shift v d).1 x) =
      (d : ℝ) - ((k : ℝ) - v.1 x) := by
    rw [hfractX, eVx]
    apply le_antisymm <;> linarith
  have hfY' : Int.fract ((Cslib.Timed.ClockValuation.shift v d).1 y) =
      (d : ℝ) - ((l : ℝ) - v.1 y) := by
    rw [hfractY, eVy]
    apply le_antisymm <;> linarith
  have hfWX' : Int.fract ((Cslib.Timed.ClockValuation.shift w e).1 x) =
      (e : ℝ) - ((k : ℝ) - w.1 x) := by
    rw [hfractWX, eWx]
    apply le_antisymm <;> linarith
  have hfWY' : Int.fract ((Cslib.Timed.ClockValuation.shift w e).1 y) =
      (e : ℝ) - ((l : ℝ) - w.1 y) := by
    rw [hfractWY, eWy]
    apply le_antisymm <;> linarith
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := d.2
  have hkcX : ((k : ℝ) + 1) ≤ (c x : ℝ) := by
    have hle : k + 1 ≤ c x := hkmX
    have hcast : (((k + 1 : ℕ)) : ℝ) ≤ ((c x : ℕ) : ℝ) := by
      exact_mod_cast hle
    have hnorm : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by simp
    rwa [hnorm] at hcast
  have hkcY : ((l : ℝ) + 1) ≤ (c y : ℝ) := by
    have hle : l + 1 ≤ c y := hkmY
    have hcast : (((l + 1 : ℕ)) : ℝ) ≤ ((c y : ℕ) : ℝ) := by
      exact_mod_cast hle
    have hnorm : (((l + 1 : ℕ)) : ℝ) = (l : ℝ) + 1 := by simp
    rwa [hnorm] at hcast
  have hactX : v.1 x ≤ (c x : ℝ) := by
    rw [eVx] at hx2
    linarith
  have hactY : v.1 y ≤ (c y : ℝ) := by
    rw [eVy] at hy2
    linarith
  have hltX : k < c x := hkmX
  have hltY : l < c y := hkmY
  have hfinX : k < c x + 1 := by omega
  have hfinY : l < c y + 1 := by omega
  have eLix : leftEvent
        (some ⟨⟨x, ⟨k, hfinX⟩⟩, hactX⟩ : EventIdx X c v) =
        (k : ℝ) - v.1 x := rfl
  have eLiy : leftEvent
        (some ⟨⟨y, ⟨l, hfinY⟩⟩, hactY⟩ : EventIdx X c v) =
        (l : ℝ) - v.1 y := rfl
  have eRix : rightEvent (w := w)
        (some ⟨⟨x, ⟨k, hfinX⟩⟩, hactX⟩ : EventIdx X c v) =
        (k : ℝ) - w.1 x := rfl
  have eRiy : rightEvent (w := w)
        (some ⟨⟨y, ⟨l, hfinY⟩⟩, hactY⟩ : EventIdx X c v) =
        (l : ℝ) - w.1 y := rfl
  have hLiff : Int.fract ((Cslib.Timed.ClockValuation.shift v d).1 x) ≤
        Int.fract ((Cslib.Timed.ClockValuation.shift v d).1 y) ↔
        leftEvent (some ⟨⟨y, ⟨l, hfinY⟩⟩, hactY⟩ : EventIdx X c v) ≤
          leftEvent (some ⟨⟨x, ⟨k, hfinX⟩⟩, hactX⟩ : EventIdx X c v) := by
    rw [hfX', hfY', eLix, eLiy]
    constructor <;> intro hh <;> linarith
  have hRiff : Int.fract ((Cslib.Timed.ClockValuation.shift w e).1 x) ≤
        Int.fract ((Cslib.Timed.ClockValuation.shift w e).1 y) ↔
        rightEvent (w := w)
          (some ⟨⟨y, ⟨l, hfinY⟩⟩, hactY⟩ : EventIdx X c v) ≤
          rightEvent (w := w)
            (some ⟨⟨x, ⟨k, hfinX⟩⟩, hactX⟩ : EventIdx X c v) := by
    rw [hfWX', hfWY', eRix, eRiy]
    constructor <;> intro hh <;> linarith
  have hagree := event_order_agree h
    (some ⟨⟨y, ⟨l, hfinY⟩⟩, hactY⟩ : EventIdx X c v)
    (some ⟨⟨x, ⟨k, hfinX⟩⟩, hactX⟩ : EventIdx X c v)
  rw [hLiff, hRiff]
  exact hagree

/-- Every delay admits a matched cut whose whole prefix is matched. Private
support for in-file use. -/
private theorem matchedCut_prefix_exists {X : Type*} [Finite X]
    {c : X → ℕ} {v w : Cslib.Timed.ClockValuation X}
    (h : Cslib.Timed.regionEquiv c v w) (d : NNReal) :
    ∃ e : NNReal, MatchedCut (c := c) v w (d : ℝ) (e : ℝ) ∧
      (0 < d → 0 < e) ∧
      ∀ u : NNReal, (u : ℝ) ≤ (e : ℝ) →
        ∃ t : NNReal, (t : ℝ) ≤ (d : ℝ) ∧
          MatchedCut (c := c) v w (t : ℝ) (u : ℝ) := by
  classical
  have := Fintype.ofFinite X
  have hFin : Finite (EventIdx X c v) := by
    unfold EventIdx
    infer_instance
  let f : EventIdx X c v → ℝ := leftEvent
  let g : EventIdx X c v → ℝ := fun i => rightEvent (w := w) i
  have hagree : ∀ i j : EventIdx X c v, (f i ≤ f j ↔ g i ≤ g j) := by
    intro i j
    exact event_order_agree h i j
  obtain ⟨eReal, hcutReal⟩ :=
    finite_cut_interpolation f g hagree (d : ℝ)
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have h01 : ((0 : ℝ) ≤ (d : ℝ) ↔ (0 : ℝ) ≤ eReal) := by
    have h0 := (hcutReal none).1
    change (f none ≤ (d : ℝ) ↔ g none ≤ eReal) at h0
    change (leftEvent none ≤ (d : ℝ) ↔ rightEvent (w := w) none ≤ eReal) at h0
    simpa only [leftEvent, rightEvent] using h0
  have h10 : ((d : ℝ) ≤ (0 : ℝ) ↔ eReal ≤ (0 : ℝ)) := by
    have h0 := (hcutReal none).2
    change ((d : ℝ) ≤ f none ↔ eReal ≤ g none) at h0
    change ((d : ℝ) ≤ leftEvent none ↔ eReal ≤ rightEvent (w := w) none) at h0
    simpa only [leftEvent, rightEvent] using h0
  have he_nonneg : 0 ≤ eReal := h01.mp hd0
  have he_pos_real : (0 : ℝ) < (d : ℝ) → (0 : ℝ) < eReal := by
    intro hdpos
    have hne : ¬ eReal ≤ 0 := fun hle => (not_le.mpr hdpos) (h10.mpr hle)
    exact lt_of_not_ge hne
  let e : NNReal := ⟨eReal, he_nonneg⟩
  have he : ((e : NNReal) : ℝ) = eReal := rfl
  refine ⟨e, ?_, ?_, ?_⟩
  · have hcut : ∀ i : EventIdx X c v,
        (leftEvent i ≤ (d : ℝ) ↔ rightEvent (w := w) i ≤ eReal) ∧
        ((d : ℝ) ≤ leftEvent i ↔ eReal ≤ rightEvent (w := w) i) := by
      intro i
      have hi := hcutReal i
      simpa only [f, g] using hi
    unfold MatchedCut
    rw [he]
    exact hcut
  · intro hdpos
    have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have heR := he_pos_real hdposR
    have h0e : (0 : ℝ) < ((e : NNReal) : ℝ) := by
      rw [he]
      exact heR
    exact_mod_cast h0e
  · intro u hu
    have huR : (u : ℝ) ≤ eReal := he ▸ hu
    let F : Option (EventIdx X c v) → ℝ :=
      fun j => match j with | none => (d : ℝ) | some i => leftEvent i
    let G : Option (EventIdx X c v) → ℝ :=
      fun j => match j with | none => eReal | some i => rightEvent (w := w) i
    have hFG : ∀ a b : Option (EventIdx X c v), (F a ≤ F b ↔ G a ≤ G b) := by
      intro a b
      cases a with
      | none =>
        cases b with
        | none => exact iff_of_true le_rfl le_rfl
        | some i =>
          have h2 := (hcutReal i).2
          simp only [f, g] at h2
          have hFn : F none = (d : ℝ) := rfl
          have hFs : F (some i) = leftEvent i := rfl
          have hGn : G none = eReal := rfl
          have hGs : G (some i) = rightEvent (w := w) i := rfl
          rw [hFn, hFs, hGn, hGs]
          exact h2
      | some i =>
        cases b with
        | none =>
          have h1 := (hcutReal i).1
          simp only [f, g] at h1
          have hFn : F none = (d : ℝ) := rfl
          have hFs : F (some i) = leftEvent i := rfl
          have hGn : G none = eReal := rfl
          have hGs : G (some i) = rightEvent (w := w) i := rfl
          rw [hFs, hFn, hGs, hGn]
          exact h1
        | some j =>
          have hord := hagree i j
          have hFs : F (some i) = leftEvent i := rfl
          have hFt : F (some j) = leftEvent j := rfl
          have hGs : G (some i) = rightEvent (w := w) i := rfl
          have hGt : G (some j) = rightEvent (w := w) j := rfl
          rw [hFs, hFt, hGs, hGt]
          simp only [f, g] at hord
          exact hord
    have : Fintype (EventIdx X c v) := Fintype.ofFinite _
    have : Finite (Option (EventIdx X c v)) := Finite.of_fintype _
    obtain ⟨tReal, htReal⟩ :=
      finite_cut_interpolation G F (fun a b => (hFG a b).symm) (u : ℝ)
    have hPre0 : G (some (none : EventIdx X c v)) = 0 := rfl
    have hPre0F : F (some (none : EventIdx X c v)) = 0 := rfl
    have h0iff := (htReal (some (none : EventIdx X c v))).1
    rw [hPre0, hPre0F] at h0iff
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := by positivity
    have ht_nonneg : 0 ≤ tReal := h0iff.mp hu0
    have hNoneG : G none = eReal := rfl
    have hNoneF : F none = (d : ℝ) := rfl
    have hnone := (htReal none).2
    rw [hNoneG, hNoneF] at hnone
    have hle : tReal ≤ (d : ℝ) := by
      have h2 : (tReal ≤ (d : ℝ) ↔ (u : ℝ) ≤ eReal) := by
        have hsymm : ((u : ℝ) ≤ eReal ↔ tReal ≤ (d : ℝ)) := hnone
        exact hsymm.symm
      exact h2.mpr huR
    let t : NNReal := ⟨tReal, ht_nonneg⟩
    have ht : ((t : NNReal) : ℝ) = tReal := rfl
    have hleT : ((t : NNReal) : ℝ) ≤ (d : ℝ) := by
      rw [ht]
      exact hle
    refine ⟨t, hleT, ?_⟩
    intro i
    have hi := htReal (some i)
    have hGs : G (some i) = rightEvent (w := w) i := rfl
    have hFs : F (some i) = leftEvent i := rfl
    rw [hGs, hFs] at hi
    obtain ⟨hi1, hi2⟩ := hi
    have e1 : (leftEvent i ≤ tReal ↔ rightEvent (w := w) i ≤ (u : ℝ)) :=
      hi1.symm
    have e2 : (tReal ≤ leftEvent i ↔ (u : ℝ) ≤ rightEvent (w := w) i) :=
      hi2.symm
    rw [ht]
    exact ⟨e1, e2⟩

/-- One-way lifting across region-equivalent sources. Private helper. -/
private theorem lift_forward {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock]
    (A : Cslib.Timed.TimedAutomaton Loc Act Clock)
    {s t : Cslib.Timed.TimedAutomaton.Config Loc Clock}
    (hst : s.1 = t.1 ∧ Cslib.Timed.regionEquiv A.ceil s.2 t.2)
    (l : Unit ⊕ Act) {s' : Cslib.Timed.TimedAutomaton.Config Loc Clock}
    (hs : (A.toLTSAbstract).Tr s l s') :
    ∃ t' : Cslib.Timed.TimedAutomaton.Config Loc Clock,
      (A.toLTSAbstract).Tr t l t' ∧
        s'.1 = t'.1 ∧ Cslib.Timed.regionEquiv A.ceil s'.2 t'.2 := by
  obtain ⟨qs, vs⟩ := s
  obtain ⟨qt, vt⟩ := t
  obtain ⟨qs', vs'⟩ := s'
  obtain ⟨hqq, hreg⟩ := hst
  simp only at hqq hreg hs ⊢
  subst qt
  cases l with
  | inl _ =>
    rw [Cslib.Timed.TimedAutomaton.toLTSAbstract_tr_inl] at hs
    obtain ⟨d, hd⟩ := hs
    obtain ⟨hloc', hval', hinv⟩ := hd
    simp only at hloc' hval' hinv
    subst qs'
    by_cases hd0 : d = 0
    · subst hd0
      have hsat0 : (A.invariant qs).Sat (vs.shift 0) := hinv 0 le_rfl
      rw [Cslib.Timed.ClockValuation.shift_zero] at hsat0
      have hvalidT : Cslib.Timed.TimedAutomaton.Valid A (qs, vt) :=
        (sat_congr_of_regionEquiv hreg _ (A.ceil_invariant qs)).mp hsat0
      have hdelayT : Cslib.Timed.TimedAutomaton.Delay A 0 (qs, vt) (qs, vt) :=
        Cslib.Timed.TimedAutomaton.delay_zero_of_valid A hvalidT
      have hTr : (A.toLTSAbstract).Tr (qs, vt) (Sum.inl ()) (qs, vt) := by
        rw [Cslib.Timed.TimedAutomaton.toLTSAbstract_tr_inl]
        exact ⟨0, hdelayT⟩
      have hreg' : Cslib.Timed.regionEquiv A.ceil vs' vt := by
        rw [hval', Cslib.Timed.ClockValuation.shift_zero]
        exact hreg
      exact ⟨(qs, vt), hTr, rfl, hreg'⟩
    · have hpos : 0 < d :=
        lt_of_le_of_ne (zero_le : (0 : NNReal) ≤ d) (fun h => hd0 h.symm)
      obtain ⟨e, hcut, _, hpre⟩ := matchedCut_prefix_exists hreg d
      have hregEnd : Cslib.Timed.regionEquiv A.ceil (vs.shift d) (vt.shift e) :=
        shift_regionEquiv hreg hcut
      have hdelayT : Cslib.Timed.TimedAutomaton.Delay A e (qs, vt) (qs, vt.shift e) := by
        refine ⟨rfl, rfl, fun u hu => ?_⟩
        have huR : (u : ℝ) ≤ (e : ℝ) := by exact_mod_cast hu
        obtain ⟨tt, httR, hcut_tu⟩ := hpre u huR
        have htt : tt ≤ d := by exact_mod_cast httR
        have hsatL : (A.invariant qs).Sat (vs.shift tt) := hinv tt htt
        have hreg_tu : Cslib.Timed.regionEquiv A.ceil (vs.shift tt) (vt.shift u) :=
          shift_regionEquiv hreg hcut_tu
        exact (sat_congr_of_regionEquiv hreg_tu _ (A.ceil_invariant qs)).mp hsatL
      have hTr : (A.toLTSAbstract).Tr (qs, vt) (Sum.inl ()) (qs, vt.shift e) := by
        rw [Cslib.Timed.TimedAutomaton.toLTSAbstract_tr_inl]
        exact ⟨e, hdelayT⟩
      have hreg' : Cslib.Timed.regionEquiv A.ceil vs' (vt.shift e) := by
        rw [hval']
        exact hregEnd
      exact ⟨(qs, vt.shift e), hTr, rfl, hreg'⟩
  | inr a =>
    rw [Cslib.Timed.TimedAutomaton.toLTSAbstract_tr_inr] at hs
    obtain ⟨g, r, hTrans, hValid, hguard, hreset_eq, hValid'⟩ := hs
    simp only at hreset_eq hValid'
    have hValidT : Cslib.Timed.TimedAutomaton.Valid A (qs, vt) :=
      (sat_congr_of_regionEquiv hreg _ (A.ceil_invariant qs)).mp hValid
    have hguardT : g.Sat vt :=
      (sat_congr_of_regionEquiv hreg _ (A.ceil_guard hTrans)).mp hguard
    have hresetReg : Cslib.Timed.regionEquiv A.ceil (vs.reset r) (vt.reset r) :=
      reset_preserves_regionEquiv hreg r
    have hValidT' : Cslib.Timed.TimedAutomaton.Valid A (qs', vt.reset r) := by
      have hsat : (A.invariant qs').Sat (vs.reset r) := by
        rw [← hreset_eq]
        exact hValid'
      exact (sat_congr_of_regionEquiv hresetReg _ (A.ceil_invariant qs')).mp hsat
    refine ⟨(qs', vt.reset r),
      (Cslib.Timed.TimedAutomaton.toLTSAbstract_tr_inr A (c := (qs, vt)) (a := a)
        (c' := (qs', vt.reset r))).mpr
        ⟨g, r, hTrans, hValidT, hguardT, rfl, hValidT'⟩, rfl, ?_⟩
    rw [hreset_eq]
    exact hresetReg

/-- Region equivalence is a bisimulation for the time-abstract semantics.
Two configurations of the same finite typed `A` are related exactly when
they have the same location and their valuations are region-equivalent at
`A.ceil`; each abstract delay or exact action transition is matched in both
directions under the same action/anonymous-delay label, and relatedness holds
at the targets. Time labels erase duration.
Source: derived here for the native separate-step/duration-erasing semantics
with bounded Boolean invariants and zero delay, following clock regions in
R. Alur and D. L. Dill (1994), Def. 4.3 and the representation after
Example 4.4, and positive time successors in the sense of Def. 4.6.
No validity, reachability, or determinism hypothesis is needed. -/
theorem region_bisim {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock]
    (A : Cslib.Timed.TimedAutomaton Loc Act Clock) :
    Cslib.LTS.IsBisimulation A.toLTSAbstract A.toLTSAbstract
      (fun (s t : Cslib.Timed.TimedAutomaton.Config Loc Clock) =>
        s.1 = t.1 ∧ Cslib.Timed.regionEquiv A.ceil s.2 t.2) := by
  intro s₁ s₂ hr μ
  constructor
  · intro s₁' h₁
    exact lift_forward A hr μ h₁
  · intro s₂' h₂
    obtain ⟨hqq, hreg⟩ := hr
    have hsymm : s₂.1 = s₁.1 ∧ Cslib.Timed.regionEquiv A.ceil s₂.2 s₁.2 :=
      ⟨Eq.symm hqq, (Cslib.Timed.regionEquiv_equivalence A.ceil).symm hreg⟩
    obtain ⟨s₁', hTr, hloc, hrel⟩ := lift_forward A hsymm μ h₂
    exact ⟨s₁', hTr, Eq.symm hloc,
      (Cslib.Timed.regionEquiv_equivalence A.ceil).symm hrel⟩

end

end RegionBisimulation

end Timed

end Cslib
