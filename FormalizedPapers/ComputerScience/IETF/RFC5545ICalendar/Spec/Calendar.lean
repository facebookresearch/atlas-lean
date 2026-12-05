/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Proleptic Gregorian civil dates

The calendar the RRULE expansion needs: dates, day counts, weekdays and month lengths.

Dates carry a year of at least 1; the Gregorian rule is applied to every such year
(proleptic). Time zones are a modeling
boundary: everything here is one fixed offset, so a day is 86400 seconds and a
calendar day advances exactly when that many seconds pass. Daylight-saving
transitions are out of scope (COVERAGE.md).

Day numbers count from 0001-01-01, which is a Monday in this calendar, so weekday
arithmetic is a remainder of the day number.
-/

namespace Rfc5545

/-- ISO weekday numbering:
Monday is 1 and Sunday is 7. -/
abbrev Weekday := Nat

/-- A Gregorian leap year. -/
def isLeap (y : Nat) : Bool :=
  if y % 400 = 0 then true else if y % 100 = 0 then false else decide (y % 4 = 0)

/-- The length of month `m` (1-based) of year `y`; `0` for a month outside 1–12. -/
def daysInMonth (y : Nat) (m : Nat) : Nat :=
  match m with
  | 1 => 31
  | 2 => if isLeap y then 29 else 28
  | 3 => 31
  | 4 => 30
  | 5 => 31
  | 6 => 30
  | 7 => 31
  | 8 => 31
  | 9 => 30
  | 10 => 31
  | 11 => 30
  | 12 => 31
  | _ => 0

/-- The twelve month indices, as a case split omega can supply. -/
theorem month_cases {m : Nat} (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨
      m = 12 := by omega

theorem daysInMonth_pos {y m : Nat} (h1 : 1 ≤ m) (h2 : m ≤ 12) : 0 < daysInMonth y m := by
  rcases month_cases h1 h2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [daysInMonth] <;> first | omega | (split <;> omega)

theorem daysInMonth_le {y m : Nat} : daysInMonth y m ≤ 31 := by
  unfold daysInMonth
  split <;> first | omega | (split <;> omega)

/-- Days of year `y` before month `m`. -/
def daysBeforeMonth (y : Nat) (m : Nat) : Nat :=
  match m with
  | 1 => 0
  | 2 => 31
  | 3 => if isLeap y then 60 else 59
  | 4 => if isLeap y then 91 else 90
  | 5 => if isLeap y then 121 else 120
  | 6 => if isLeap y then 152 else 151
  | 7 => if isLeap y then 182 else 181
  | 8 => if isLeap y then 213 else 212
  | 9 => if isLeap y then 244 else 243
  | 10 => if isLeap y then 274 else 273
  | 11 => if isLeap y then 305 else 304
  | 12 => if isLeap y then 335 else 334
  | _ => 0

theorem daysBeforeMonth_succ {y m : Nat} (h1 : 1 ≤ m) (h2 : m < 12) :
    daysBeforeMonth y (m + 1) = daysBeforeMonth y m + daysInMonth y m := by
  rcases month_cases h1 (by omega : m ≤ 12) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [daysBeforeMonth, daysInMonth] <;> first | omega | (split <;> omega)

/-- Leap years strictly before year `y`, counting from year 1. -/
def leapsBefore (y : Nat) : Nat := (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400

/-- Days from 0001-01-01 to `y`-01-01. -/
def daysBeforeYear (y : Nat) : Nat := 365 * (y - 1) + leapsBefore y

theorem daysBeforeYear_succ {y : Nat} (h : 1 ≤ y) :
    daysBeforeYear (y + 1) = daysBeforeYear y + (if isLeap y then 366 else 365) := by
  have hleap : isLeap y = true ∨ isLeap y = false := by
    unfold isLeap
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · rename_i h100 h4
        by_cases hc : y % 4 = 0
        · exact Or.inl (by rw [decide_eq_true hc])
        · exact Or.inr (by rw [decide_eq_false hc])
  unfold daysBeforeYear leapsBefore
  rcases hleap with hl | hl
  · rw [ite_eq_left hl]
    unfold isLeap at hl
    split at hl
    · omega
    · split at hl
      · exact absurd hl (by decide)
      · rename_i h100 h4
        have : y % 4 = 0 := of_decide_eq_true hl
        omega
  · rw [ite_eq_right (by rw [hl]; exact Bool.false_ne_true)]
    unfold isLeap at hl
    split at hl
    · exact absurd hl (by decide)
    · split at hl
      · rename_i h400 h100
        omega
      · rename_i h400 h100
        have : ¬ (y % 4 = 0) := of_decide_eq_false hl
        omega

/-- A civil date in the proleptic Gregorian calendar. -/
structure Date where
  /-- Year, at least 1. -/
  y : Nat
  /-- Month, 1–12. -/
  m : Nat
  /-- Day of the month, 1 to `daysInMonth y m`. -/
  d : Nat
deriving DecidableEq, Repr

namespace Date

/-- A date is well formed when its month and day are in range for its year. -/
def valid (t : Date) : Prop :=
  1 ≤ t.y ∧ 1 ≤ t.m ∧ t.m ≤ 12 ∧ 1 ≤ t.d ∧ t.d ≤ daysInMonth t.y t.m

end Date

/-- Validity of dates is decidable; scoped to `Rfc5545`. -/
scoped instance : DecidablePred Date.valid := fun t => by unfold Date.valid; infer_instance

namespace Date

/-- Days from 0001-01-01 (which is day 0). -/
def dayNumber (t : Date) : Nat :=
  daysBeforeYear t.y + daysBeforeMonth t.y t.m + (t.d - 1)

/-- The ISO weekday: 0001-01-01 is a Monday, so Monday is 1 and Sunday is 7. -/
def dow (t : Date) : Weekday := t.dayNumber % 7 + 1

theorem dow_pos (t : Date) : 1 ≤ t.dow := by
  show 1 ≤ t.dayNumber % 7 + 1
  omega

theorem dow_le (t : Date) : t.dow ≤ 7 := by
  show t.dayNumber % 7 + 1 ≤ 7
  have h : t.dayNumber % 7 < 7 := Nat.mod_lt _ (by omega)
  omega

/-- The first day of the next month, or of the next year after December. -/
def firstOfNextMonth (t : Date) : Date :=
  if t.m < 12 then ⟨t.y, t.m + 1, 1⟩ else ⟨t.y + 1, 1, 1⟩

/-- The next calendar day. -/
def next (t : Date) : Date :=
  if t.d < daysInMonth t.y t.m then ⟨t.y, t.m, t.d + 1⟩ else firstOfNextMonth t

/-- The previous calendar day. The day before 0001-01-01 has year 0, which `valid` rejects:
the calendar starts at 0001-01-01, so a backward shift past it leaves the calendar. -/
def prev (t : Date) : Date :=
  if 1 < t.d then ⟨t.y, t.m, t.d - 1⟩
  else if 1 < t.m then ⟨t.y, t.m - 1, daysInMonth t.y (t.m - 1)⟩
  else ⟨t.y - 1, 12, 31⟩

theorem valid_next {t : Date} (h : t.valid) : (next t).valid := by
  obtain ⟨y, m, d⟩ := t
  obtain ⟨hy, hm1, hm2, hd1, hd2⟩ := h
  simp only [valid, next, firstOfNextMonth] at *
  split
  · dsimp only
    exact ⟨hy, hm1, hm2, by omega, by omega⟩
  · split
    · dsimp only
      exact ⟨hy, by omega, by omega, by omega,
        daysInMonth_pos (y := y) (m := m + 1) (by omega) (by omega)⟩
    · dsimp only
      exact ⟨by omega, by omega, by omega, by omega, by simp [daysInMonth]⟩

/-- Advancing one calendar day advances the day number by one. -/
theorem dayNumber_next {t : Date} (h : t.valid) : (next t).dayNumber = t.dayNumber + 1 := by
  obtain ⟨y, m, d⟩ := t
  obtain ⟨hy, hm1, hm2, hd1, hd2⟩ := h
  simp only [next, firstOfNextMonth, dayNumber] at *
  split
  · simp; omega
  · rename_i hfull
    have hd : d = daysInMonth y m := by omega
    split
    · rename_i h12
      have e := daysBeforeMonth_succ (y := y) (m := m) hm1 h12
      simp only [e, hd]
      omega
    · have hm : m = 12 := by omega
      have e := daysBeforeYear_succ (y := y) hy
      subst hm
      simp only [e, hd]
      simp only [daysBeforeMonth, daysInMonth]
      split <;> omega

/-- `addDays t n` is `t` shifted by `n` days, stepping one day at a time so that the
month and year roll over exactly as the calendar does. -/
def addDaysNat (t : Date) : Nat → Date
  | 0 => t
  | n + 1 => addDaysNat (next t) n

/-- Going back `n` days. -/
def subDaysNat (t : Date) : Nat → Date
  | 0 => t
  | n + 1 => subDaysNat (prev t) n

/-- Shifting by a signed number of days. -/
def addDays (t : Date) (n : Int) : Date :=
  if n < 0 then subDaysNat t n.natAbs else addDaysNat t n.natAbs

theorem valid_addDaysNat {t : Date} (h : t.valid) : ∀ n, (addDaysNat t n).valid
  | 0 => h
  | n + 1 => valid_addDaysNat (valid_next h) n

/-- The day number of `addDaysNat t n` is `t`'s plus `n`. -/
theorem dayNumber_addDaysNat {t : Date} (h : t.valid) :
    ∀ n, (addDaysNat t n).dayNumber = t.dayNumber + n
  | 0 => by simp [addDaysNat]
  | n + 1 => by
    have := dayNumber_addDaysNat (t := next t) (valid_next h) n
    simp only [addDaysNat, this, dayNumber_next h]
    omega

/-- Weekdays advance with the day number. -/
theorem dow_addDaysNat {t : Date} (h : t.valid) (n : Nat) :
    (addDaysNat t n).dow = (t.dayNumber + n) % 7 + 1 := by
  unfold dow
  rw [dayNumber_addDaysNat h n]

/-- The `n` consecutive calendar days from `t` on, `t` first, generated with one `next`
per day. -/
def daysFrom (t : Date) : Nat → List Date
  | 0 => []
  | n + 1 => t :: daysFrom (next t) n

/-- `daysFrom` lists `t` shifted by `0, 1, …, n - 1` days: the same dates as one
`addDaysNat` per shift, which would take `0 + 1 + ⋯ + (n - 1)` steps instead of `n`. -/
theorem daysFrom_eq_map_addDaysNat (t : Date) (n : Nat) :
    daysFrom t n = (List.range n).map (addDaysNat t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, daysFrom, ih (next t)]
    rfl


end Date

/-- An instant: a calendar date and a second of the local day. The zone offset is
fixed, so the stamp is affine in both components. -/
structure Instant where
  /-- The local calendar date. -/
  date : Date
  /-- Seconds since local midnight, below 86400. -/
  sec : Nat
deriving DecidableEq, Repr

namespace Instant

/-- Seconds since 0001-01-01T00:00 local, which orders instants. -/
def stamp (i : Instant) : Nat := i.date.dayNumber * 86400 + i.sec

/-- An instant is well formed when its date is and its second of day is in range. -/
def valid (i : Instant) : Prop := i.date.valid ∧ i.sec < 86400

end Instant

/-- Validity of instants is decidable; scoped to `Rfc5545`. -/
scoped instance : DecidablePred Instant.valid := fun i => by unfold Instant.valid; infer_instance

namespace Instant

/-- Move the date by `n` days, keeping the clock time. -/
def addDays (i : Instant) (n : Int) : Instant :=
  { i with date := i.date.addDays n }

/-- An instant on an earlier calendar day is earlier. -/
theorem stamp_lt_of_dayNumber_lt {a b : Instant} (ha : a.valid)
    (h : a.date.dayNumber < b.date.dayNumber) : a.stamp < b.stamp := by
  unfold stamp
  have hstep : a.date.dayNumber + 1 ≤ b.date.dayNumber := h
  have hsec := ha.2
  calc a.date.dayNumber * 86400 + a.sec
      < (a.date.dayNumber + 1) * 86400 := by omega
    _ ≤ b.date.dayNumber * 86400 := Nat.mul_le_mul_right 86400 hstep
    _ ≤ b.date.dayNumber * 86400 + b.sec := by omega

end Instant

end Rfc5545
