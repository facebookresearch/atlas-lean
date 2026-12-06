/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `days_from_civil` and `civil_from_days` from Howard Hinnant's date algorithms
  (https://howardhinnant.github.io/date_algorithms.html), released into the public domain
  by Howard Hinnant.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9110HttpSemantics.Text

/-!
# HTTP-date and Retry-After (RFC 9110 §5.6.7, §10.2.3)

The three formats are given as renderers of their fields (`imfFixdate`, `rfc850Date`,
`asctimeDate`, `asctimeDate2`). For fields within their digit widths each renders a string of its
format, and every string of the format renders from some fields; that correspondence holds by
construction and is not a proved theorem. A field wider than its width keeps all its digits, so
it renders a malformed string, never a different valid timestamp.
Recipient parsing of the three formats is not formalized. `Fields.valid` follows RFC 5322 §3.3,
which §5.6.7 adopts: the day lies within its month, the day name is the one the date implies,
and the time of day lies in 00:00:00-23:59:60, where second 60 is the leap second 23:59:60
(`timeValid`).

`instant` is a POSIX-style count of seconds since 1970-01-01T00:00:00Z on the proleptic
Gregorian calendar, with every day 86,400 seconds long. It is a lossy abstraction of UTC: a leap
second 23:59:60 gets the same value as the next day's 00:00:00, and differences of instants
(`delayUntil`) do not count leap seconds. No leap-second table is modeled.
-/

set_option autoImplicit false

namespace HttpSemantics.HttpDate

open Rfc9111Cache

/-- Gregorian leap year. -/
def isLeap (y : Int) : Bool :=
  (decide (y % 4 = 0) && !decide (y % 100 = 0)) || decide (y % 400 = 0)

/-- Days in month `m` (1-12) of year `y`. -/
def daysInMonth (y : Int) (m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeap y then 29 else 28
  | _ => 0

/-- Days from 1970-01-01 to the civil date `y-m-d` (proleptic Gregorian; Hinnant's
`days_from_civil`). Lean's `Int` division rounds down for positive divisors, so the C version's
adjustment for truncating division is not needed. -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := y' / 400
  let yoe : Int := y' - era * 400
  let mp : Int := if m > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy : Int := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Day names (RFC 9110 `day-name`), Monday first. -/
def dayNames : List (List Char) :=
  [cs!"Mon", cs!"Tue", cs!"Wed", cs!"Thu", cs!"Fri", cs!"Sat", cs!"Sun"]

/-- Long day names (RFC 9110 `day-name-l`, used by the RFC 850 format), Monday first. -/
def longDayNames : List (List Char) :=
  [cs!"Monday", cs!"Tuesday", cs!"Wednesday", cs!"Thursday", cs!"Friday", cs!"Saturday",
    cs!"Sunday"]
/-- Month names, January first. -/
def monthNames : List (List Char) :=
  [cs!"Jan", cs!"Feb", cs!"Mar", cs!"Apr", cs!"May", cs!"Jun", cs!"Jul", cs!"Aug", cs!"Sep",
    cs!"Oct", cs!"Nov", cs!"Dec"]

/-- The name of a one-based month; month 0 and months above 12 have no name (empty), so they
render a malformed string. -/
def monthName : Nat → List Char
  | 0 => []
  | m + 1 => monthNames.getD m []

/-- The fields of a timestamp, as digit values. `dayName` indexes `dayNames` (0 = Monday) and
`month` is 1-12; `year` has four digits, or two for the RFC 850 format. -/
structure Fields where
  /-- The day of the week, 0 for Monday. -/
  dayName : Nat
  /-- The day of the month, from 1. -/
  day : Nat
  /-- The month, 1 for January. -/
  month : Nat
  /-- The year (two digits in the RFC 850 format). -/
  year : Nat
  /-- The hour, 0-23. -/
  hour : Nat
  /-- The minute, 0-59. -/
  minute : Nat
  /-- The second, 0-60. -/
  second : Nat
  deriving DecidableEq, Repr

/-- A digit character. -/
def digitChar (n : Nat) : Char := Char.ofNat ('0'.toNat + n % 10)

/-- The last `w` decimal digits of `n`, zero-padded (most significant first). -/
def fixedDigits : Nat → Nat → List Char
  | 0, _ => []
  | w + 1, n => fixedDigits w (n / 10) ++ [digitChar n]

/-- The number of decimal digits of `n` (1 for 0), with at least `fuel` steps available. -/
def numDigits : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n => if n < 10 then 1 else numDigits fuel (n / 10) + 1

/-- `n` in decimal, zero-padded to at least `w` digits. A value wider than `w` keeps all its
digits, so it renders as an over-width (malformed) field, never as a different valid one. -/
def digitsOf (w n : Nat) : List Char := fixedDigits (max w (numDigits n n)) n

/-- `time-of-day = hour ":" minute ":" second`. -/
def timeOfDay (f : Fields) : List Char :=
  digitsOf 2 f.hour ++ ':' :: digitsOf 2 f.minute ++ ':' :: digitsOf 2 f.second

/-- `IMF-fixdate = day-name "," SP date1 SP time-of-day SP GMT`. -/
def imfFixdate (f : Fields) : List Char :=
  dayNames.getD f.dayName [] ++ ',' :: ' ' :: digitsOf 2 f.day ++ ' ' ::
    monthName f.month ++ ' ' :: digitsOf 4 f.year ++ ' ' :: timeOfDay f ++
    [' ', 'G', 'M', 'T']

/-- `rfc850-date = day-name-l "," SP date2 SP time-of-day SP GMT`, `date2 = day "-" month "-"
2DIGIT`. -/
def rfc850Date (f : Fields) : List Char :=
  longDayNames.getD f.dayName [] ++ ',' :: ' ' :: digitsOf 2 f.day ++ '-' ::
    monthName f.month ++ '-' :: digitsOf 2 f.year ++ ' ' :: timeOfDay f ++
    [' ', 'G', 'M', 'T']

/-- `asctime-date = day-name SP date3 SP time-of-day SP year` with a space-padded one-digit day,
`date3 = month SP ( SP 1DIGIT )`. -/
def asctimeDate (f : Fields) : List Char :=
  dayNames.getD f.dayName [] ++ ' ' :: monthName f.month ++ ' ' :: ' ' ::
    digitsOf 1 f.day ++ ' ' :: timeOfDay f ++ ' ' :: digitsOf 4 f.year

/-- The `asctime-date` variant with a two-digit day, `date3 = month SP 2DIGIT`. -/
def asctimeDate2 (f : Fields) : List Char :=
  dayNames.getD f.dayName [] ++ ' ' :: monthName f.month ++ ' ' ::
    digitsOf 2 f.day ++ ' ' :: timeOfDay f ++ ' ' :: digitsOf 4 f.year

/-- RFC 5322 §3.3 time-of-day range 00:00:00 through 23:59:60 (60 only as 23:59:60). -/
def timeValid (h m s : Nat) : Bool := h ≤ 23 && m ≤ 59 && (s ≤ 59 || (h == 23 && m == 59 && s == 60))

/-- The day of the week of a civil date, 0 for Monday (1970-01-01 was a Thursday). -/
def weekday (y : Int) (m d : Nat) : Nat := ((daysFromCivil y m d + 3) % 7).toNat

/-- Field ranges for a four-digit-year timestamp: the year is 1900 or later (RFC 5322 §3.3) and
fits `4DIGIT`, the day lies within its month, the day name is the one the date implies (RFC
5322 §3.3: "the day-of-week ... MUST be the day implied by the date"), and the time is valid. -/
def Fields.valid (f : Fields) : Bool :=
  decide (f.dayName = weekday f.year f.month f.day) && 1 ≤ f.month && f.month ≤ 12 && 1 ≤ f.day &&
    f.day ≤ daysInMonth f.year f.month && 1900 ≤ f.year && f.year ≤ 9999 &&
    timeValid f.hour f.minute f.second

/-- POSIX-style seconds since the epoch of a timestamp in year `y` (days of 86,400 seconds; a
leap second shares its value with the next second). -/
def instantIn (f : Fields) (y : Int) : Int :=
  daysFromCivil y f.month f.day * 86400 + f.hour * 3600 + f.minute * 60 + f.second

/-- Seconds since the epoch of a four-digit-year timestamp. -/
def instant (f : Fields) : Int := instantIn f f.year

/-- The civil date and second of day of an instant (Hinnant's `civil_from_days`, with Lean's
rounding-down `Int` division in place of the C version's adjustments). -/
def civilOf (t : Int) : Int × Nat × Nat × Nat :=
  let days : Int := t / 86400
  let sod : Nat := (t % 86400).toNat
  let z : Int := days + 719468
  let era : Int := z / 146097
  let doe : Int := z - era * 146097
  let yoe : Int := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy : Int := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp : Int := (5 * doy + 2) / 153
  let d : Int := doy - (153 * mp + 2) / 5 + 1
  let m : Int := if mp < 10 then mp + 3 else mp - 9
  (yoe + era * 400 + (if m ≤ 2 then 1 else 0), m.toNat, d.toNat, sod)

/-- §5.6.7 two-digit years: "Recipients of a timestamp value in rfc850-date format ... MUST
interpret a timestamp that appears to be more than 50 years in the future as representing the
most recent year in the past that had the same last two digits." The candidate is the year with
those digits in the century of receipt; `horizon` is the instant 50 years after receipt, whose
calendar arithmetic the RFC leaves open. -/
def rfc850Year (f : Fields) (receiptYear horizon : Int) : Int :=
  let y0 := receiptYear / 100 * 100 + f.year
  if instantIn f y0 ≤ horizon then y0 else y0 - 100

/-- §10.2.3 `delay-seconds = 1*DIGIT`. -/
def delaySeconds? (v : List Char) : Option Nat := if isDigits v then some (decimal v) else none

/-- §10.2.3: the wait for an HTTP-date received at `now`, in POSIX-style seconds (leap seconds not
counted); a date in the past means no wait. -/
def delayUntil (date now : Int) : Nat := (date - now).toNat

end HttpSemantics.HttpDate
