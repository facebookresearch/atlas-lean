/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Timed.RegionBisimulation
public import CSLibExtTest.Logics.Timed.TimedAutomatonTests
import Mathlib.Tactic.NormNum

/-!
# Region bisimulation distinct-delay tests

Distinct-positive-delay case: starts at `1 / 4` and `3 / 4` with
complementary delays to `1` and a shared delay to `1` versus `3 / 2`.
Also covers guard-before-partial-reset, zero-delay validity and
nonconvex-invariant checks.
-/

@[expose]
public section

namespace RegionBisimDifferentDelaysTest

open Cslib.Timed

/-- One location, one action, one clock, trivial invariant, ceiling 1.
Source: derived here for the distinct-delay checks. -/
public noncomputable def A : TimedAutomaton Unit Unit Unit where
  initial := Set.univ
  invariant := fun _ => .tt
  Trans := fun _ _ _ _ _ => False
  ceil := fun _ => 1
  ceil_guard := by
    intro q a g r q' h
    exact False.elim h
  ceil_invariant := by
    intro q x
    change (0 : ℕ) ≤ 1
    exact Nat.zero_le 1

/-- Constant valuation with value `r`.
Source: derived here for the distinct-delay checks. -/
public noncomputable def constVal (r : ℝ) (hr : 0 ≤ r) :
    ClockValuation Unit :=
  ⟨fun _ => r, fun _ => hr⟩

/-- Delay from `v` by `d` stays inside the trivial invariant. -/
private theorem delayTrue (v : ClockValuation Unit) (d : NNReal)
    (tgt : ClockValuation Unit) (h : tgt = v.shift d) :
    TimedAutomaton.Delay A d ((), v) ((), tgt) :=
  ⟨rfl, h, fun _ _ => True.intro⟩

/-- Quarter duration as a named nonnegative real.
Source: derived here for the distinct-delay checks. -/
public noncomputable def d14 : NNReal := ⟨(1 / 4 : ℝ), by norm_num⟩

/-- Three-quarter duration as a named nonnegative real.
Source: derived here for the distinct-delay checks. -/
public noncomputable def d34 : NNReal := ⟨(3 / 4 : ℝ), by norm_num⟩

/-- Start valuation at `1 / 4`.
Source: derived here for the distinct-delay checks. -/
public noncomputable def v14 : ClockValuation Unit :=
  constVal (1 / 4 : ℝ) (by norm_num)

/-- Start valuation at `3 / 4`.
Source: derived here for the distinct-delay checks. -/
public noncomputable def v34 : ClockValuation Unit :=
  constVal (3 / 4 : ℝ) (by norm_num)

/-- (a) The non-identical starts are region-equivalent at ceiling 1.
Source: derived here. -/
public theorem starts_regionEquiv :
    Cslib.Timed.regionEquiv A.ceil v14 v34 := by
  apply (Cslib.Timed.regionEquiv_iff_sigEquiv A.ceil v14 v34).mpr
  constructor
  · intro x
    cases x
    have h1 :
        Cslib.Timed.intvClass (A.ceil ()) (v14.1 ()) =
          Cslib.Timed.IntvClass.openIvl 0 := by
      change Cslib.Timed.intvClass 1 (1 / 4 : ℝ) =
        Cslib.Timed.IntvClass.openIvl 0
      exact (Cslib.Timed.intvClass_openIvl 1 0 (1 / 4 : ℝ)
        (by norm_num)).mpr
        ⟨by norm_num, by norm_num, by norm_num⟩
    have h2 :
        Cslib.Timed.intvClass (A.ceil ()) (v34.1 ()) =
          Cslib.Timed.IntvClass.openIvl 0 := by
      change Cslib.Timed.intvClass 1 (3 / 4 : ℝ) =
        Cslib.Timed.IntvClass.openIvl 0
      exact (Cslib.Timed.intvClass_openIvl 1 0 (3 / 4 : ℝ)
        (by norm_num)).mpr
        ⟨by norm_num, by norm_num, by norm_num⟩
    rw [h1, h2]
  · intro x y d1 d2 _ _
    cases x
    cases y
    exact iff_of_true le_rfl le_rfl

/-- Endpoints after complementary delays both equal the boundary value. -/
private theorem endpoints_eq :
    v14.shift d34 = v34.shift d14 := by
  apply ClockValuation.ext
  intro x
  cases x
  change (1 / 4 : ℝ) + (3 / 4 : ℝ) = (3 / 4 : ℝ) + (1 / 4 : ℝ)
  norm_num

/-- (b) Complementary durations yield related endpoints at 1.
Source: derived here. -/
public theorem comp_delays_related :
    ∃ (w1 w2 : ClockValuation Unit),
      TimedAutomaton.Delay A d34 ((), v14) ((), w1) ∧
      TimedAutomaton.Delay A d14 ((), v34) ((), w2) ∧
      w1.1 () = 1 ∧ w2.1 () = 1 ∧
      Cslib.Timed.regionEquiv A.ceil w1 w2 := by
  refine ⟨_, _, delayTrue v14 _ _ rfl, delayTrue v34 _ _ rfl,
    ?_, ?_, ?_⟩
  · change (1 / 4 : ℝ) + (3 / 4 : ℝ) = (1 : ℝ)
    norm_num
  · change (3 / 4 : ℝ) + (1 / 4 : ℝ) = (1 : ℝ)
    norm_num
  · rw [endpoints_eq]
    exact (Cslib.Timed.regionEquiv_equivalence A.ceil).refl _

/-- (c) The same duration on both sides gives 1 versus 3 / 2.
Source: derived here. -/
public theorem same_delay_breaks :
    ¬ Cslib.Timed.regionEquiv A.ceil
      (v14.shift d34) (v34.shift d34) := by
  intro h
  have hcmp := Cslib.Timed.regionEquiv_cmp_nat (X := Unit)
    (c := A.ceil) () 1 h (by change 1 ≤ 1; exact le_rfl)
  obtain ⟨hle, _, _, _, _⟩ := hcmp
  simp only [Nat.cast_one] at hle
  have hw1 : (v14.shift d34).1 () ≤ (1 : ℝ) := by
    change (1 / 4 : ℝ) + (3 / 4 : ℝ) ≤ (1 : ℝ)
    norm_num
  have hw2 : ¬ (v34.shift d34).1 () ≤ (1 : ℝ) := by
    change ¬ (3 / 4 : ℝ) + (3 / 4 : ℝ) ≤ (1 : ℝ)
    norm_num
  exact hw2 (hle.mp hw1)

/-- (d) `region_bisim` matches a delay step from a distinct start.
Source: derived here. -/
public theorem bisim_matches_delay :
    ∃ (s2' : TimedAutomaton.Config Unit Unit),
      (TimedAutomaton.toLTSAbstract A).Tr ((), v34) (.inl ()) s2' ∧
      s2'.1 = () ∧
      Cslib.Timed.regionEquiv A.ceil (v14.shift d34) s2'.2 := by
  have hb : Cslib.LTS.IsBisimulation (TimedAutomaton.toLTSAbstract A)
      (TimedAutomaton.toLTSAbstract A)
      (fun (s t : TimedAutomaton.Config Unit Unit) =>
        s.1 = t.1 ∧ Cslib.Timed.regionEquiv A.ceil s.2 t.2) :=
    Cslib.Timed.RegionBisimulation.region_bisim A
  have hr : ((), v14).1 = ((), v34).1 ∧
      Cslib.Timed.regionEquiv A.ceil ((), v14).2 ((), v34).2 :=
    ⟨rfl, starts_regionEquiv⟩
  have hTr : (TimedAutomaton.toLTSAbstract A).Tr ((), v14) (.inl ())
      ((), v14.shift d34) := by
    rw [TimedAutomaton.toLTSAbstract_tr_inl]
    exact ⟨_, delayTrue v14 _ _ rfl⟩
  obtain ⟨s2', hTr2, hrel⟩ := hb.follow_fst hr hTr
  exact ⟨s2', hTr2, hrel.1.symm, hrel.2⟩

#print axioms Cslib.Timed.RegionBisimulation.region_bisim
#print axioms starts_regionEquiv
#print axioms comp_delays_related
#print axioms same_delay_breaks
#print axioms bisim_matches_delay

end RegionBisimDifferentDelaysTest

namespace RegionBisimGuardResetTest

open Cslib.Timed
open Cslib.Timed.TimedAutomatonTests

/-- Two clocks, one guarded edge `0 -> 1` with `x0 ≥ 1`.
Source: derived here for the guard-order and partial-reset checks. -/
public noncomputable def guardTimer :
    TimedAutomaton (Fin 2) Bool (Fin 2) where
  initial := {0}
  invariant := fun _ => ClockConstraint.tt
  Trans := fun q a g r q' =>
    q = 0 ∧ a = true ∧ g = ClockConstraint.ge 0 1 ∧
      r = {0} ∧ q' = 1
  ceil := fun _ => 1
  ceil_guard := by
    rintro _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    decide
  ceil_invariant := by decide

/-- The single edge of `guardTimer`.
Source: derived here for the guard-order and partial-reset checks. -/
public theorem guardTimer_trans (q : Fin 2) (a : Bool)
    (g : ClockConstraint (Fin 2)) (r : Set (Fin 2)) (q' : Fin 2) :
    guardTimer.Trans q a g r q' ↔
      (q = 0 ∧ a = true ∧ g = ClockConstraint.ge 0 1 ∧
        r = {0} ∧ q' = 1) :=
  Iff.rfl

/-- Guard holds at `(3, 4)` but fails after resetting clock `0`.
Source: derived here; readings are exactly `0` and `4`. -/
public theorem guard_before_after_reset :
    (ClockConstraint.ge (0 : Fin 2) 1).Sat threeFour ∧
      ¬ (ClockConstraint.ge (0 : Fin 2) 1).Sat
        (threeFour.reset {0}) ∧
      (threeFour.reset ({0} : Set (Fin 2))).1 0 = 0 ∧
      (threeFour.reset ({0} : Set (Fin 2))).1 1 = 4 := by
  refine ⟨?_, ?_, partialResetTimer_values.1,
    partialResetTimer_values.2⟩
  · rw [ClockConstraint.sat_ge, threeFour_zero]
    norm_num
  · rw [ClockConstraint.sat_ge, partialResetTimer_values.1]
    norm_num

/-- The same edge yields a real labeled step to location `1`.
Source: derived here for the guard-order and partial-reset checks. -/
public theorem guard_step_labeled :
    TimedAutomaton.Step guardTimer true (0, threeFour)
      (1, threeFour.reset {0}) ∧
      (threeFour.reset ({0} : Set (Fin 2))).1 0 = 0 ∧
      (threeFour.reset ({0} : Set (Fin 2))).1 1 = 4 := by
  refine ⟨?_, partialResetTimer_values.1,
    partialResetTimer_values.2⟩
  refine ⟨ClockConstraint.ge 0 1, {0}, ?_, ?_, ?_, rfl, ?_⟩
  · rw [guardTimer_trans]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · show (ClockConstraint.tt).Sat threeFour
    exact True.intro
  · rw [ClockConstraint.sat_ge, threeFour_zero]
    norm_num
  · show (ClockConstraint.tt).Sat (threeFour.reset {0})
    exact True.intro

/-- Labeled abstract transition with the exact `true` action.
Source: derived here for the guard-order and partial-reset checks. -/
public theorem guard_tr_labeled :
    (TimedAutomaton.toLTSAbstract guardTimer).Tr (0, threeFour)
      (.inr true) (1, threeFour.reset {0}) := by
  exact (TimedAutomaton.toLTSAbstract_tr_inr guardTimer).mpr
    guard_step_labeled.1

/-- Backward clause: from location 0 the `true` action has a match ending at location `1`.
Source: derived here for the guard-order and partial-reset checks. -/
public theorem bisim_back_matches_action :
    ∃ (s1' : TimedAutomaton.Config (Fin 2) (Fin 2)),
      (TimedAutomaton.toLTSAbstract guardTimer).Tr (0, threeFour)
        (.inr true) s1' ∧
        s1'.1 = 1 ∧
        Cslib.Timed.regionEquiv guardTimer.ceil
          (threeFour.reset {0}) s1'.2 := by
  have hb : Cslib.LTS.IsBisimulation
      (TimedAutomaton.toLTSAbstract guardTimer)
      (TimedAutomaton.toLTSAbstract guardTimer)
      (fun (s t : TimedAutomaton.Config (Fin 2) (Fin 2)) =>
        s.1 = t.1 ∧ Cslib.Timed.regionEquiv guardTimer.ceil s.2 t.2) :=
    Cslib.Timed.RegionBisimulation.region_bisim guardTimer
  let src : TimedAutomaton.Config (Fin 2) (Fin 2) :=
    ((0 : Fin 2), threeFour)
  have hr : src.1 = src.1 ∧
      Cslib.Timed.regionEquiv guardTimer.ceil src.2 src.2 :=
    ⟨rfl, (Cslib.Timed.regionEquiv_equivalence guardTimer.ceil).refl _⟩
  obtain ⟨s1', hTr1, hrel⟩ := hb.follow_snd (s₁ := src) (s₂ := src)
    (μ := Sum.inr true) (s₂' := ((1 : Fin 2), threeFour.reset {0}))
    hr guard_tr_labeled
  exact ⟨s1', hTr1, hrel.1,
    (Cslib.Timed.regionEquiv_equivalence guardTimer.ceil).symm hrel.2⟩

#print axioms guardTimer_trans
#print axioms guard_before_after_reset
#print axioms guard_step_labeled
#print axioms guard_tr_labeled
#print axioms bisim_back_matches_action

end RegionBisimGuardResetTest

namespace RegionBisimZeroDelayTest

open Cslib.Timed
open Cslib.Timed.TimedAutomatonTests

/-- Zero delay stays from a valid start but never from `badConfig`.
Source: derived here for the zero-delay checks. -/
public theorem zero_delay_valid_vs_invalid :
    TimedAutomaton.Delay lightTimer 0 (0, ClockValuation.zero (Fin 1))
      (0, ClockValuation.zero (Fin 1)) ∧
      ∀ c' : TimedAutomaton.Config (Fin 2) (Fin 1),
        ¬ TimedAutomaton.Delay lightTimer 0 badConfig c' :=
  ⟨lightTimer_delay_zero_self, badConfig_no_delay_zero⟩

#print axioms zero_delay_valid_vs_invalid

end RegionBisimZeroDelayTest

namespace RegionBisimNonconvexTest

open Cslib.Timed
open Cslib.Timed.TimedAutomatonTests

/-- The nonconvex invariant fails at the interior point `3 / 2`.
Source: derived here for the nonconvex-path checks. -/
public theorem nonconvex_midpoint_fails :
    ¬ (nonconvexTimer.invariant 0).Sat
      ((ClockValuation.zero (Fin 1)).shift (3 / 2 : NNReal)) := by
  intro h
  rw [nonconvexTimer_invariant] at h
  simp only [ClockConstraint.Sat, ClockConstraint.sat_ge] at h
  rw [shift_val] at h
  exact h ⟨by norm_num [NNReal.coe_div], by norm_num [NNReal.coe_div]⟩

/-- Endpoints at `0` and `3` are valid but the full delay is impossible.
Source: derived here for the nonconvex-path checks. -/
public theorem nonconvex_endpoints_no_delay :
    (nonconvexTimer.invariant 0).Sat (ClockValuation.zero (Fin 1)) ∧
      (nonconvexTimer.invariant 0).Sat
        ((ClockValuation.zero (Fin 1)).shift 3) ∧
      ∀ c' : TimedAutomaton.Config (Fin 1) (Fin 1),
        ¬ TimedAutomaton.Delay nonconvexTimer 3
          (0, ClockValuation.zero (Fin 1)) c' :=
  ⟨nonconvex_endpoints_valid.1, nonconvex_endpoints_valid.2,
    nonconvex_no_delay_three⟩

#print axioms nonconvex_midpoint_fails
#print axioms nonconvex_endpoints_no_delay

end RegionBisimNonconvexTest
