/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.Sorting.CPythonListsort.Equivalence.Powerloop
import Mathlib

/-!
# Total correctness of `powerloop`

This file discharges the input bounds, trace-safety, termination, quotient-bit,
and concrete range obligations for CPython's 64-bit `powerloop` transcription.
The transcription results assume `ValidPowerloopInput`, which includes the
platform list-length bound `n ≤ PY_LIST_MAX = 2 ^ 60 - 1`; the natural-number
termination results assume the same bound on `n`.
-/

namespace CPythonListsort

/-- The C preconditions for two adjacent, nonempty runs inside a list, together with the
selected platform's list-length bound: all four words are nonnegative as signed 64-bit values,
`0 < n1`, `0 < n2`, the runs `[s1, s1 + n1)` and `[s1 + n1, s1 + n1 + n2)` end within `n`
(`s1 + n1 + n2 ≤ n`), and `n ≤ PY_LIST_MAX`. -/
def ValidPowerloopInput (s1 n1 n2 n : PySSize) : Prop :=
  s1.Nonnegative ∧ n1.Nonnegative ∧ n2.Nonnegative ∧ n.Nonnegative ∧
    0 < n1.toNat ∧ 0 < n2.toNat ∧
    s1.toNat + n1.toNat + n2.toNat ≤ n.toNat ∧
    n.toNat ≤ PY_LIST_MAX

theorem pyListMax_eq : PY_LIST_MAX = 2 ^ 60 - 1 := by
  norm_num [PY_LIST_MAX, PY_SSIZE_T_MAX, PY_OBJECT_PTR_BYTES]

/-- Under `ValidPowerloopInput`, the doubled run midpoints `a = 2 * s1 + n1` and
`b = a + n1 + n2` satisfy `0 < n`, `a < b < 2 * n`, and `a`, `b`, `2 * a`, `2 * b < 2 ^ 63`. -/
theorem powerloopInputBounds (s1 n1 n2 n : PySSize)
    (hvalid : ValidPowerloopInput s1 n1 n2 n) :
    let a := 2 * s1.toNat + n1.toNat
    let b := a + n1.toNat + n2.toNat
    0 < n.toNat ∧ a < b ∧ b < 2 * n.toNat ∧
      a < 2 ^ 63 ∧ b < 2 ^ 63 ∧
      2 * a < 2 ^ 63 ∧ 2 * b < 2 ^ 63 := by
  rcases hvalid with ⟨_, _, _, _, hn1, hn2, hsum, hnmax⟩
  rw [pyListMax_eq] at hnmax
  norm_num at hnmax ⊢
  omega

/-- The interval invariant for the arbitrary-precision recurrence: `0 < n` and
`a < b < 2 * n`. -/
def PowerloopNatBounds (n : Nat) (state : PowerloopNatState) : Prop :=
  0 < n ∧ state.a < state.b ∧ state.b < 2 * n

/-- From an unstopped state satisfying `PowerloopNatBounds`, one natural step either stops, or
leaves the state unstopped, preserves `PowerloopNatBounds`, and doubles the gap `b - a`. -/
theorem powerloopNatStep_bounds (n : Nat) (state : PowerloopNatState)
    (hstopped : state.stopped = false)
    (hbounds : PowerloopNatBounds n state) :
    let next := powerloopNatStep n state
    next.stopped = true ∨
      (next.stopped = false ∧ PowerloopNatBounds n next ∧
        next.b - next.a = 2 * (state.b - state.a)) := by
  rcases hbounds with ⟨hn, hab, hbn⟩
  by_cases hna : n ≤ state.a
  · have hnb : n ≤ state.b := le_trans hna hab.le
    right
    simp [powerloopNatStep, hstopped, hna, PowerloopNatBounds]
    omega
  · by_cases hnb : n ≤ state.b
    · left
      simp [powerloopNatStep, hstopped, hna, hnb]
    · right
      simp [powerloopNatStep, hstopped, hna, hnb, PowerloopNatBounds]
      omega

/-- Every active step increments the result exactly once, independently of its branch. -/
theorem powerloopNatStep_result (n : Nat) (state : PowerloopNatState)
    (hstopped : state.stopped = false) :
    (powerloopNatStep n state).result = state.result + 1 := by
  simp only [powerloopNatStep, hstopped, Bool.false_eq_true, ite_false]
  split <;> split <;> simp_all

@[simp] theorem powerloopNatLoop_of_stopped (fuel n : Nat) (state : PowerloopNatState)
    (hstopped : state.stopped = true) :
    powerloopNatLoop fuel n state = state := by
  cases fuel <;> simp [powerloopNatLoop, hstopped]

/-- Starting from an unstopped state satisfying `PowerloopNatBounds`, if `fuel` iterations leave
the loop unstopped, then the final state satisfies `PowerloopNatBounds`, its result is the initial
result plus `fuel`, and its gap `b - a` is `2 ^ fuel` times the initial gap. -/
theorem powerloopNatLoop_unstopped_gap (fuel n : Nat) (state : PowerloopNatState)
    (hstopped : state.stopped = false)
    (hbounds : PowerloopNatBounds n state) :
    let out := powerloopNatLoop fuel n state
    out.stopped = false →
      PowerloopNatBounds n out ∧
      out.result = state.result + fuel ∧
      out.b - out.a = 2 ^ fuel * (state.b - state.a) := by
  induction fuel generalizing state with
  | zero =>
      simp [powerloopNatLoop, hbounds, hstopped]
  | succ fuel ih =>
      simp only [powerloopNatLoop, hstopped, Bool.false_eq_true, ite_false]
      let next := powerloopNatStep n state
      have hstep := powerloopNatStep_bounds n state hstopped hbounds
      change next.stopped = true ∨
        (next.stopped = false ∧ PowerloopNatBounds n next ∧
          next.b - next.a = 2 * (state.b - state.a)) at hstep
      rcases hstep with hnext | ⟨hnext, hnextBounds, hgap⟩
      · rw [powerloopNatLoop_of_stopped fuel n next hnext]
        simp [hnext]
      · intro hout
        have htail := ih next hnext hnextBounds hout
        rcases htail with ⟨houtBounds, hresult, htailGap⟩
        refine ⟨houtBounds, ?_, ?_⟩
        · have hstepResult : next.result = state.result + 1 := by
            simpa [next] using powerloopNatStep_result n state hstopped
          change (powerloopNatLoop fuel n next).result = state.result + (fuel + 1)
          omega
        · rw [htailGap, hgap, Nat.pow_succ]
          ac_rfl

/-- A bounded execution can increment the result at most once per unit of fuel. -/
theorem powerloopNatLoop_result_le (fuel n : Nat) (state : PowerloopNatState) :
    (powerloopNatLoop fuel n state).result ≤ state.result + fuel := by
  induction fuel generalizing state with
  | zero => simp [powerloopNatLoop]
  | succ fuel ih =>
      cases hstopped : state.stopped with
      | true => simp [powerloopNatLoop, hstopped]
      | false =>
          simp only [powerloopNatLoop, hstopped, Bool.false_eq_true, ite_false]
          have htail := ih (powerloopNatStep n state)
          have hstep := powerloopNatStep_result n state hstopped
          omega

/-- Sixty iterations stop the loop from an unstopped state satisfying `PowerloopNatBounds`
(`0 < n`, `a < b < 2 * n`) whose gap `b - a` is at least two, provided `n ≤ PY_LIST_MAX`. -/
theorem powerloopNatLoop_stops_by_sixty_of_bounds (n : Nat) (state : PowerloopNatState)
    (hstopped : state.stopped = false)
    (hbounds : PowerloopNatBounds n state)
    (hgap : 2 ≤ state.b - state.a)
    (hnmax : n ≤ PY_LIST_MAX) :
    (powerloopNatLoop 60 n state).stopped = true := by
  by_contra hnot
  have houtFalse : (powerloopNatLoop 60 n state).stopped = false := by
    cases h : (powerloopNatLoop 60 n state).stopped <;> simp_all
  have hrun := powerloopNatLoop_unstopped_gap 60 n state hstopped hbounds houtFalse
  rcases hrun with ⟨houtBounds, _, houtGap⟩
  rcases houtBounds with ⟨_, houtAB, houtBN⟩
  rw [pyListMax_eq] at hnmax
  norm_num at houtGap hnmax
  have hgapUpper :
      (powerloopNatLoop 60 n state).b - (powerloopNatLoop 60 n state).a < 2 * n := by
    omega
  omega

private theorem pySSize_nonnegative_of_double_lt (x : PySSize)
    (hfit : 2 * x.toNat < 2 ^ 63) : x.Nonnegative := by
  rw [PySSize.Nonnegative, BitVec.msb_eq_false_iff_two_mul_lt]
  norm_num at hfit ⊢
  omega

/-- For a nonnegative `n` with `n ≤ PY_LIST_MAX` and an unstopped state whose natural projection
satisfies `PowerloopNatBounds`, the `fuel`-step trace meets every finite-width safety premise
(`PowerloopTraceSafe`), for every `fuel`. -/
theorem powerloopTraceSafe_of_bounds (fuel : Nat) (n : PySSize) (state : PowerloopState)
    (hn : n.Nonnegative)
    (hnmax : n.toNat ≤ PY_LIST_MAX)
    (hstopped : state.stopped = false)
    (hbounds : PowerloopNatBounds n.toNat state.toNatState) :
    PowerloopTraceSafe fuel n state := by
  induction fuel generalizing state with
  | zero => trivial
  | succ fuel ih =>
      rcases hbounds with ⟨hnpos, hab, hbn⟩
      change state.a.toNat < state.b.toNat at hab
      change state.b.toNat < 2 * n.toNat at hbn
      have hbFit : 2 * state.b.toNat < 2 ^ 63 := by
        rw [pyListMax_eq] at hnmax
        norm_num at hnmax ⊢
        omega
      have haFit : 2 * state.a.toNat < 2 ^ 63 := by omega
      have haNonnegative := pySSize_nonnegative_of_double_lt state.a haFit
      have hbNonnegative := pySSize_nonnegative_of_double_lt state.b hbFit
      have hsafe : PowerloopStepSafe n state :=
        ⟨hn, haNonnegative, hbNonnegative, hab.le, haFit, hbFit⟩
      simp only [PowerloopTraceSafe, hstopped, Bool.false_eq_true, ite_false]
      refine ⟨hsafe, ?_⟩
      have heq := powerloopStep_eq_spec_of_stepSafe n state hsafe
      have hstateStopped : state.toNatState.stopped = false := by
        simpa [PowerloopState.toNatState] using hstopped
      have hstep := powerloopNatStep_bounds n.toNat state.toNatState
        hstateStopped ⟨hnpos, hab, hbn⟩
      have hstoppedEq := congrArg (fun s : PowerloopNatState => s.stopped) heq
      rcases hstep with hnextStopped | ⟨hnextRunning, hnextBounds, _⟩
      · have hbitStopped : (powerloopStep n state).stopped = true := by
          change (powerloopStep n state).toNatState.stopped = true
          exact hstoppedEq.trans hnextStopped
        cases fuel <;> simp [PowerloopTraceSafe, hbitStopped]
      · have hbitRunning : (powerloopStep n state).stopped = false := by
          change (powerloopStep n state).toNatState.stopped = false
          exact hstoppedEq.trans hnextRunning
        apply ih (powerloopStep n state) hbitRunning
        rw [heq]
        exact hnextBounds

/-- Under `ValidPowerloopInput`, the 64-bit doubled-midpoint initialization does not wrap: the
words `a := 2 * s1 + n1` and `b := a + n1 + n2` satisfy `a.toNat = 2 * s1.toNat + n1.toNat`
and `b.toNat = 2 * s1.toNat + n1.toNat + n1.toNat + n2.toNat`. -/
theorem powerloopInitial_toNat (s1 n1 n2 n : PySSize)
    (hvalid : ValidPowerloopInput s1 n1 n2 n) :
    let a : PySSize := 2 * s1 + n1
    let b : PySSize := a + n1 + n2
    a.toNat = 2 * s1.toNat + n1.toNat ∧
      b.toNat = 2 * s1.toNat + n1.toNat + n1.toNat + n2.toNat := by
  have hbounds := powerloopInputBounds s1 n1 n2 n hvalid
  dsimp only at hbounds ⊢
  rcases hbounds with ⟨_, _, _, ha, hb, _, _⟩
  have htwo : (2 : PySSize).toNat = 2 := by decide
  have hmul : ((2 : PySSize) * s1).toNat = 2 * s1.toNat := by
    apply BitVec.toNat_mul_of_lt
    rw [htwo]
    norm_num at ha ⊢
    omega
  have haNat : (2 * s1 + n1).toNat = 2 * s1.toNat + n1.toNat := by
    calc
      (2 * s1 + n1).toNat = (2 * s1).toNat + n1.toNat :=
        BitVec.toNat_add_of_lt (by rw [hmul]; norm_num at ha ⊢; omega)
      _ = 2 * s1.toNat + n1.toNat := by rw [hmul]
  have habNat : ((2 * s1 + n1) + n1).toNat =
      2 * s1.toNat + n1.toNat + n1.toNat := by
    calc
      ((2 * s1 + n1) + n1).toNat = (2 * s1 + n1).toNat + n1.toNat :=
        BitVec.toNat_add_of_lt (by rw [haNat]; norm_num at hb ⊢; omega)
      _ = 2 * s1.toNat + n1.toNat + n1.toNat := by rw [haNat]
  constructor
  · exact haNat
  · calc
      ((2 * s1 + n1) + n1 + n2).toNat =
          ((2 * s1 + n1) + n1).toNat + n2.toNat :=
        BitVec.toNat_add_of_lt (by rw [habNat]; norm_num at hb ⊢; omega)
      _ = 2 * s1.toNat + n1.toNat + n1.toNat + n2.toNat := by rw [habNat]

/-- Under `ValidPowerloopInput`, all 64 transcribed loop iterations are representation-safe. -/
private theorem powerloopTraceSafetyCore (s1 n1 n2 n : PySSize)
    (hvalid : ValidPowerloopInput s1 n1 n2 n) :
    let a := 2 * s1 + n1
    let b := a + n1 + n2
    PowerloopTraceSafe 64 n { result := 0, a := a, b := b, stopped := false } := by
  rcases hvalid with ⟨hs1, hn1, hn2, hn, hn1pos, hn2pos, hsum, hnmax⟩
  have hvalid' : ValidPowerloopInput s1 n1 n2 n :=
    ⟨hs1, hn1, hn2, hn, hn1pos, hn2pos, hsum, hnmax⟩
  have hbounds := powerloopInputBounds s1 n1 n2 n hvalid'
  have hinit := powerloopInitial_toNat s1 n1 n2 n hvalid'
  dsimp only at hbounds hinit ⊢
  rcases hbounds with ⟨hnpos, hab, hbn, _, _, _, _⟩
  rcases hinit with ⟨haNat, hbNat⟩
  apply powerloopTraceSafe_of_bounds 64 n _ hn hnmax rfl
  simp only [PowerloopState.toNatState]
  rw [haNat, hbNat]
  exact ⟨hnpos, hab, hbn⟩

/-- The residue whose high half is the quotient bit inspected at position `k`. -/
def powerloopResidue (x n k : Nat) : Nat :=
  (2 ^ k * x) % (2 * n)

/-- Quotient bits are exactly division of the doubled-modulus residue by `n`. -/
theorem powerloopQuotientBit_eq_residue_div (x n k : Nat) :
    powerloopQuotientBit x n k = powerloopResidue x n k / n := by
  unfold powerloopQuotientBit powerloopResidue
  rw [← Nat.mod_mul_right_div_self]
  congr 2
  omega

private theorem powerloopResidue_succ_base (x n k : Nat) :
    powerloopResidue x n (k + 1) =
      (2 * powerloopResidue x n k) % (2 * n) := by
  unfold powerloopResidue
  rw [Nat.pow_succ]
  have hmul : 2 ^ k * 2 * x = 2 * (2 ^ k * x) := by ring
  rw [hmul]
  simp only [Nat.mul_mod, Nat.mod_mod]

theorem powerloopResidue_succ_of_lt (x n k : Nat)
    (hres : powerloopResidue x n k < n) :
    powerloopResidue x n (k + 1) = 2 * powerloopResidue x n k := by
  rw [powerloopResidue_succ_base]
  rw [Nat.mod_eq_of_lt]
  omega

theorem powerloopResidue_succ_of_ge (x n k : Nat)
    (hn : 0 < n)
    (hge : n ≤ powerloopResidue x n k) :
    powerloopResidue x n (k + 1) = 2 * (powerloopResidue x n k - n) := by
  have hmodulus : 0 < 2 * n := by omega
  have hreslt : powerloopResidue x n k < 2 * n := by
    exact Nat.mod_lt _ hmodulus
  rw [powerloopResidue_succ_base]
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem powerloopQuotientBit_eq_zero_iff (x n k : Nat) (hn : 0 < n) :
    powerloopQuotientBit x n k = 0 ↔ powerloopResidue x n k < n := by
  rw [powerloopQuotientBit_eq_residue_div]
  constructor
  · intro hzero
    by_contra hnot
    have hge : n ≤ powerloopResidue x n k := by omega
    have hlt : powerloopResidue x n k < 2 * n :=
      Nat.mod_lt _ (by omega)
    have hone : powerloopResidue x n k / n = 1 := by
      exact Nat.div_eq_of_lt_le (by omega) hlt
    omega
  · intro hlt
    exact Nat.div_eq_of_lt hlt

theorem powerloopQuotientBit_eq_one_iff (x n k : Nat) (hn : 0 < n) :
    powerloopQuotientBit x n k = 1 ↔ n ≤ powerloopResidue x n k := by
  rw [powerloopQuotientBit_eq_residue_div]
  constructor
  · intro hone
    by_contra hnot
    have hzero : powerloopResidue x n k / n = 0 :=
      Nat.div_eq_of_lt (by omega)
    omega
  · intro hge
    have hlt : powerloopResidue x n k < 2 * n :=
      Nat.mod_lt _ (by omega)
    exact Nat.div_eq_of_lt_le (by omega) hlt

/-- While running, the state is the residue at the next bit; once stopped, it records the first
differing bit. -/
def PowerloopNatQuotientInvariant (a b n : Nat) (state : PowerloopNatState) : Prop :=
  if state.stopped then
    ∃ k, state.result = k + 1 ∧ IsFirstDifferingQuotientBit a b n k
  else
    ∃ k, state.result = k ∧
      state.a = powerloopResidue a n k ∧
      state.b = powerloopResidue b n k ∧
      ∀ j < k, powerloopQuotientBit a n j = powerloopQuotientBit b n j

theorem powerloopNatQuotientInvariant_init (a b n : Nat)
    (ha : a < 2 * n) (hb : b < 2 * n) :
    PowerloopNatQuotientInvariant a b n
      { result := 0, a := a, b := b, stopped := false } := by
  simp [PowerloopNatQuotientInvariant, powerloopResidue, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

/-- One natural step from an unstopped state satisfying `PowerloopNatBounds` preserves the
quotient-bit interpretation. -/
theorem powerloopNatQuotientInvariant_step (a b n : Nat) (state : PowerloopNatState)
    (hstopped : state.stopped = false)
    (hbounds : PowerloopNatBounds n state)
    (hinvariant : PowerloopNatQuotientInvariant a b n state) :
    PowerloopNatQuotientInvariant a b n (powerloopNatStep n state) := by
  rcases hbounds with ⟨hn, hab, hbn⟩
  simp only [PowerloopNatQuotientInvariant, hstopped, Bool.false_eq_true, ite_false] at hinvariant
  rcases hinvariant with ⟨k, hresult, haState, hbState, hprior⟩
  by_cases hna : n ≤ state.a
  · have hnb : n ≤ state.b := le_trans hna hab.le
    have haBit : powerloopQuotientBit a n k = 1 := by
      rw [powerloopQuotientBit_eq_one_iff a n k hn]
      rwa [← haState]
    have hbBit : powerloopQuotientBit b n k = 1 := by
      rw [powerloopQuotientBit_eq_one_iff b n k hn]
      rwa [← hbState]
    have haNext := powerloopResidue_succ_of_ge a n k hn (by rwa [← haState])
    have hbNext := powerloopResidue_succ_of_ge b n k hn (by rwa [← hbState])
    simp only [powerloopNatStep, hstopped, Bool.false_eq_true, ite_false, hna, ite_true]
    simp only [PowerloopNatQuotientInvariant, Bool.false_eq_true, ite_false]
    refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
    · simpa [haState] using haNext.symm
    · simpa [hbState] using hbNext.symm
    · intro j hj
      by_cases hjk : j < k
      · exact hprior j hjk
      · have hjEq : j = k := by omega
        subst j
        rw [haBit, hbBit]
  · by_cases hnb : n ≤ state.b
    · have haBit : powerloopQuotientBit a n k = 0 := by
        rw [powerloopQuotientBit_eq_zero_iff a n k hn]
        rw [← haState]
        omega
      have hbBit : powerloopQuotientBit b n k = 1 := by
        rw [powerloopQuotientBit_eq_one_iff b n k hn]
        rwa [← hbState]
      simp only [powerloopNatStep, hstopped, Bool.false_eq_true, ite_false, hna, hnb,
        ite_true, PowerloopNatQuotientInvariant]
      exact ⟨k, by omega, haBit, hbBit, hprior⟩
    · have haBit : powerloopQuotientBit a n k = 0 := by
        rw [powerloopQuotientBit_eq_zero_iff a n k hn]
        rw [← haState]
        omega
      have hbBit : powerloopQuotientBit b n k = 0 := by
        rw [powerloopQuotientBit_eq_zero_iff b n k hn]
        rw [← hbState]
        omega
      have haNext := powerloopResidue_succ_of_lt a n k (by rw [← haState]; omega)
      have hbNext := powerloopResidue_succ_of_lt b n k (by rw [← hbState]; omega)
      simp only [powerloopNatStep, hstopped, Bool.false_eq_true, ite_false, hna, hnb]
      simp only [PowerloopNatQuotientInvariant, Bool.false_eq_true, ite_false]
      refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
      · simpa [haState] using haNext.symm
      · simpa [hbState] using hbNext.symm
      · intro j hj
        by_cases hjk : j < k
        · exact hprior j hjk
        · have hjEq : j = k := by omega
          subst j
          rw [haBit, hbBit]

/-- From an unstopped state satisfying `PowerloopNatBounds` and the quotient-bit invariant,
any number of iterations preserves the quotient-bit invariant. -/
theorem powerloopNatQuotientInvariant_loop (fuel a b n : Nat)
    (state : PowerloopNatState)
    (hstopped : state.stopped = false)
    (hbounds : PowerloopNatBounds n state)
    (hinvariant : PowerloopNatQuotientInvariant a b n state) :
    PowerloopNatQuotientInvariant a b n (powerloopNatLoop fuel n state) := by
  induction fuel generalizing state with
  | zero => simpa [powerloopNatLoop] using hinvariant
  | succ fuel ih =>
      simp only [powerloopNatLoop, hstopped, Bool.false_eq_true, ite_false]
      let next := powerloopNatStep n state
      have hnextInvariant :=
        powerloopNatQuotientInvariant_step a b n state hstopped hbounds hinvariant
      have hstep := powerloopNatStep_bounds n state hstopped hbounds
      change next.stopped = true ∨
        (next.stopped = false ∧ PowerloopNatBounds n next ∧
          next.b - next.a = 2 * (state.b - state.a)) at hstep
      rcases hstep with hnextStopped | ⟨hnextRunning, hnextBounds, _⟩
      · rw [powerloopNatLoop_of_stopped fuel n next hnextStopped]
        exact hnextInvariant
      · exact ih next hnextRunning hnextBounds hnextInvariant

/-- Splitting the fuel produces the same execution as running the two portions successively. -/
theorem powerloopNatLoop_add (first second n : Nat) (state : PowerloopNatState) :
    powerloopNatLoop (first + second) n state =
      powerloopNatLoop second n (powerloopNatLoop first n state) := by
  induction first generalizing state with
  | zero => simp [powerloopNatLoop]
  | succ first ih =>
      cases hstopped : state.stopped with
      | true => simp [powerloopNatLoop, hstopped]
      | false =>
          simp only [Nat.succ_add, powerloopNatLoop, hstopped, Bool.false_eq_true, ite_false]
          exact ih (powerloopNatStep n state)

/-- For `0 < n ≤ PY_LIST_MAX`, `a < b < 2 * n`, and `b - a ≥ 2`, the arbitrary-precision
recurrence started at `a`, `b` has stopped within its 64-step budget, and its result is `k + 1`
for some `k < 60` that is the first zero-based position at which the quotient bits
`((2 ^ k * a) / n) % 2` and `((2 ^ k * b) / n) % 2` differ (`IsFirstDifferingQuotientBit`:
`0` for `a`, `1` for `b`, equal at every earlier position). -/
theorem powerloopNatResult_of_gap_two (a b n : Nat)
    (hn : 0 < n)
    (hab : a < b)
    (hbn : b < 2 * n)
    (hgap : 2 ≤ b - a)
    (hnmax : n ≤ PY_LIST_MAX) :
    let initial : PowerloopNatState :=
      { result := 0, a := a, b := b, stopped := false }
    let out := powerloopNatLoop 64 n initial
    out.stopped = true ∧
      ∃ k < 60, out.result = k + 1 ∧ IsFirstDifferingQuotientBit a b n k := by
  let initial : PowerloopNatState :=
    { result := 0, a := a, b := b, stopped := false }
  have hbounds : PowerloopNatBounds n initial := ⟨hn, hab, hbn⟩
  have hstop60 := powerloopNatLoop_stops_by_sixty_of_bounds n initial rfl hbounds hgap hnmax
  have houtEq : powerloopNatLoop 64 n initial = powerloopNatLoop 60 n initial := by
    calc
      powerloopNatLoop 64 n initial = powerloopNatLoop (60 + 4) n initial := by norm_num
      _ = powerloopNatLoop 4 n (powerloopNatLoop 60 n initial) :=
        powerloopNatLoop_add 60 4 n initial
      _ = powerloopNatLoop 60 n initial :=
        powerloopNatLoop_of_stopped 4 n _ hstop60
  have hstop64 : (powerloopNatLoop 64 n initial).stopped = true := by
    rw [houtEq]
    exact hstop60
  have hinitialInvariant : PowerloopNatQuotientInvariant a b n initial := by
    exact powerloopNatQuotientInvariant_init a b n (by omega) hbn
  have houtInvariant := powerloopNatQuotientInvariant_loop 64 a b n initial
    rfl hbounds hinitialInvariant
  have hexists : ∃ k,
      (powerloopNatLoop 64 n initial).result = k + 1 ∧
        IsFirstDifferingQuotientBit a b n k := by
    simpa [PowerloopNatQuotientInvariant, hstop64] using houtInvariant
  rcases hexists with ⟨k, hresult, hfirst⟩
  have hresultLe60 : (powerloopNatLoop 64 n initial).result ≤ 60 := by
    rw [houtEq]
    simpa [initial] using powerloopNatLoop_result_le 60 n initial
  exact ⟨hstop64, k, by omega, hresult, hfirst⟩

/-- For `0 < n ≤ PY_LIST_MAX` and any `a < b < 2 * n`, the arbitrary-precision recurrence started
at `a`, `b` has stopped within its 64-step budget, and its result is `k + 1` for some `k < 61`
that is the first zero-based position at which the quotient bits `((2 ^ k * a) / n) % 2` and
`((2 ^ k * b) / n) % 2` differ (`IsFirstDifferingQuotientBit`: `0` for `a`, `1` for `b`, equal
at every earlier position). -/
theorem powerloopNatResult (a b n : Nat)
    (hn : 0 < n)
    (hab : a < b)
    (hbn : b < 2 * n)
    (hnmax : n ≤ PY_LIST_MAX) :
    let initial : PowerloopNatState :=
      { result := 0, a := a, b := b, stopped := false }
    let out := powerloopNatLoop 64 n initial
    out.stopped = true ∧
      ∃ k < 61, out.result = k + 1 ∧ IsFirstDifferingQuotientBit a b n k := by
  let initial : PowerloopNatState :=
    { result := 0, a := a, b := b, stopped := false }
  have hbounds : PowerloopNatBounds n initial := ⟨hn, hab, hbn⟩
  have hstop61 : (powerloopNatLoop 61 n initial).stopped = true := by
    by_contra hnot
    have houtFalse : (powerloopNatLoop 61 n initial).stopped = false := by
      cases h : (powerloopNatLoop 61 n initial).stopped <;> simp_all
    have hrun := powerloopNatLoop_unstopped_gap 61 n initial rfl hbounds houtFalse
    rcases hrun with ⟨houtBounds, _, houtGap⟩
    rcases houtBounds with ⟨_, houtAB, houtBN⟩
    rw [pyListMax_eq] at hnmax
    norm_num at houtGap hnmax
    have hgapInitial : 1 ≤ initial.b - initial.a := by
      simp [initial]
      omega
    have hgapUpper :
        (powerloopNatLoop 61 n initial).b - (powerloopNatLoop 61 n initial).a <
          2 * n := by
      omega
    omega
  have houtEq : powerloopNatLoop 64 n initial = powerloopNatLoop 61 n initial := by
    calc
      powerloopNatLoop 64 n initial = powerloopNatLoop (61 + 3) n initial := by norm_num
      _ = powerloopNatLoop 3 n (powerloopNatLoop 61 n initial) :=
        powerloopNatLoop_add 61 3 n initial
      _ = powerloopNatLoop 61 n initial :=
        powerloopNatLoop_of_stopped 3 n _ hstop61
  have hstop64 : (powerloopNatLoop 64 n initial).stopped = true := by
    rw [houtEq]
    exact hstop61
  have hinitialInvariant : PowerloopNatQuotientInvariant a b n initial :=
    powerloopNatQuotientInvariant_init a b n (by omega) hbn
  have houtInvariant := powerloopNatQuotientInvariant_loop 64 a b n initial
    rfl hbounds hinitialInvariant
  have hexists : ∃ k,
      (powerloopNatLoop 64 n initial).result = k + 1 ∧
        IsFirstDifferingQuotientBit a b n k := by
    simpa [PowerloopNatQuotientInvariant, hstop64] using houtInvariant
  rcases hexists with ⟨k, hresult, hfirst⟩
  have hresultLe61 : (powerloopNatLoop 64 n initial).result ≤ 61 := by
    rw [houtEq]
    simpa [initial] using powerloopNatLoop_result_le 61 n initial
  exact ⟨hstop64, k, by omega, hresult, hfirst⟩

/-- Under `ValidPowerloopInput` (nonnegative words, nonempty adjacent runs ending within `n`, and
`n ≤ PY_LIST_MAX`), the traced 64-bit transcription has stopped within its 64-step budget, and
`powerloop s1 n1 n2 n = k + 1` for some `k < 60` that is the first zero-based position at which
the quotient bits `((2 ^ k * a) / n) % 2` and `((2 ^ k * b) / n) % 2` differ
(`IsFirstDifferingQuotientBit`: `0` for `a`, `1` for `b`, equal at every earlier position), for
the doubled run midpoints `a = 2 * s1 + n1` and `b = a + n1 + n2`. -/
theorem powerloopResult (s1 n1 n2 n : PySSize)
    (hvalid : ValidPowerloopInput s1 n1 n2 n) :
    let a := 2 * s1.toNat + n1.toNat
    let b := a + n1.toNat + n2.toNat
    (powerloopTraced s1 n1 n2 n).stopped = true ∧
      ∃ k < 60,
        powerloop s1 n1 n2 n = k + 1 ∧ IsFirstDifferingQuotientBit a b n.toNat k := by
  have hbounds := powerloopInputBounds s1 n1 n2 n hvalid
  have htrace := powerloopTraceSafetyCore s1 n1 n2 n hvalid
  have hprojection :
      (powerloopTraced s1 n1 n2 n).toNatState = powerloopNatSpec s1 n1 n2 n := by
    apply powerloopTraced_eq_spec_of_traceSafe
    · simpa using hbounds.2.2.2.1
    · simpa [Nat.add_assoc] using hbounds.2.2.2.2.1
    · exact htrace
  dsimp only at hbounds ⊢
  rcases hbounds with ⟨hn, hab, hbn, _, _, _, _⟩
  have hgap : 2 ≤
      (2 * s1.toNat + n1.toNat + n1.toNat + n2.toNat) -
        (2 * s1.toNat + n1.toNat) := by
    rcases hvalid with ⟨_, _, _, _, hn1, hn2, _, _⟩
    omega
  have hnat := powerloopNatResult_of_gap_two
    (2 * s1.toNat + n1.toNat)
    (2 * s1.toNat + n1.toNat + n1.toNat + n2.toNat)
    n.toNat hn hab hbn hgap hvalid.2.2.2.2.2.2.2
  dsimp only [powerloopNatSpec] at hnat
  have hstoppedEq := congrArg (fun state : PowerloopNatState => state.stopped) hprojection
  have hresultEq := congrArg (fun state : PowerloopNatState => state.result) hprojection
  simp only [PowerloopState.toNatState] at hstoppedEq hresultEq
  rcases hnat with ⟨hnatStopped, k, hk, hnatResult, hfirst⟩
  refine ⟨?_, k, hk, ?_, hfirst⟩
  · exact hstoppedEq.trans hnatStopped
  · unfold powerloop
    exact hresultEq.trans hnatResult

/-- Under `ValidPowerloopInput`, the 64-step trace from the 64-bit initialization meets every
finite-width safety premise (`PowerloopTraceSafe`), and the traced execution has stopped within
that budget. -/
theorem powerloopTraceSafety (s1 n1 n2 n : PySSize)
    (hvalid : ValidPowerloopInput s1 n1 n2 n) :
    let a := 2 * s1 + n1
    let b := a + n1 + n2
    PowerloopTraceSafe 64 n { result := 0, a := a, b := b, stopped := false } ∧
      (powerloopTraced s1 n1 n2 n).stopped = true := by
  exact ⟨powerloopTraceSafetyCore s1 n1 n2 n hvalid,
    (powerloopResult s1 n1 n2 n hvalid).1⟩

/-- The concrete power bound consumed by stack-depth accounting. -/
def POWER_BOUND : Nat := 60

theorem powerBound_relation : POWER_BOUND + 1 = 61 ∧ 61 < MAX_MERGE_PENDING := by
  decide

/-- Under `ValidPowerloopInput` (which includes `n ≤ PY_LIST_MAX`), the `powerloop` result is in
`[1, POWER_BOUND] = [1, 60]`; reserving one additional unpowered top run still remains strictly
below CPython's 64-entry pending-run capacity. -/
theorem powerRange (s1 n1 n2 n : PySSize)
    (hvalid : ValidPowerloopInput s1 n1 n2 n) :
    1 ≤ powerloop s1 n1 n2 n ∧
      powerloop s1 n1 n2 n ≤ POWER_BOUND ∧
      POWER_BOUND + 1 < MAX_MERGE_PENDING := by
  have hresult := powerloopResult s1 n1 n2 n hvalid
  dsimp only at hresult
  rcases hresult with ⟨_, k, hk, hpower, _⟩
  constructor
  · omega
  constructor
  · simp only [POWER_BOUND]
    omega
  · exact powerBound_relation.2

end CPythonListsort
