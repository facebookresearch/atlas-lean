/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`civil_from_days` in Howard Hinnant, "chrono-Compatible Low-Level Date Algorithms"
(https://howardhinnant.github.io/date_algorithms.html), public domain.
-/

/-!
# RFC 3339: Internet date/time format

An executable reading of RFC 3339 (July 2002) section 5.6 (grammar), section 5.7 (restrictions)
and section 4.2 (numeric offsets are "local time minus UTC").

* `parse` recognizes `date-time` and returns its fields; `isDateTime` is its success test.
* `daysFromCivil` and `civilFromDays` are two independent calendar oracles for the proleptic
  Gregorian calendar: a leap-year counting formula from 1970-01-01, and an era-based inverse
  adapted from Howard Hinnant's `civil_from_days` (https://howardhinnant.github.io/date_algorithms.html).
  `Examples/Spec.lean` checks they invert each other on sample dates.
* `denote` is the instant a `date-time` names, as an `Instant`: a leap-free coordinate in units
  of `10^-scale` seconds, where `scale` is the number of `time-secfrac` digits, and a `leap`
  flag. The coordinate gives every UTC day 86400 seconds: days since 1970-01-01 times 86400
  plus the UTC time of day. It does not count inserted leap seconds (Appendix D lists 22 through
  1998-12-31), so it is not the time elapsed since 1970-01-01T00:00:00Z. Two instants are
  compared with `Instant.sameAs`, which does not depend on the scale.

Leap seconds: `parse` checks only the `00-60` bound of `time-second`. The section 5.7 rule that
`60` occurs only at an announced positive leap second (and `58` is the maximum at a negative one)
needs the IERS table and is not modeled, so `parse` over-accepts `60` (and `59` at a negative
leap second). `denote` keeps a leap second distinct: second `60` gets the coordinate of second
`59` of the same minute and the `leap` flag, so it equals neither `:59` nor the next minute's
`:00`.
The section 5.6 note on a space in place of `T` is a reader's option and is not accepted.
-/

set_option autoImplicit false

namespace Rfc3339

/-- `DIGIT`. -/
def isDigit (c : Char) : Bool := decide ('0' ≤ c) && decide (c ≤ '9')

/-- The value of a `DIGIT`. -/
def digitVal (c : Char) : Nat := c.toNat - 48

/-- The value of a run of digits, most significant first. -/
def digitsVal (cs : List Char) : Nat := cs.foldl (fun a c => a * 10 + digitVal c) 0

/-- Section 5.7 and Appendix C: Gregorian leap years. -/
def isLeap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- Section 5.7: the maximum `date-mday` of month `m` in year `y`. -/
def maxMday (y m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30
  else 31

/-- Character class at position `k` of `full-date "T" partial-time` without `time-secfrac`:
`YYYY-MM-DDTHH:MM:SS` (19 characters). The section 5.6 note allows lowercase `t`. -/
def fixedClass (k : Nat) (c : Char) : Bool :=
  if k == 4 || k == 7 then c == '-'
  else if k == 10 then c == 'T' || c == 't'
  else if k == 13 || k == 16 then c == ':'
  else isDigit c

/-- `time-offset`: `Z` (UTC), or a signed `time-numoffset`. -/
inductive Offset where
  | utc
  | num (negative : Bool) (hour minute : Nat)
  deriving DecidableEq, Repr

/-- The fields of a `date-time`. -/
structure DateTime where
  /-- `date-fullyear`. -/
  year : Nat
  /-- `date-month`. -/
  month : Nat
  /-- `date-mday`. -/
  day : Nat
  /-- `time-hour`. -/
  hour : Nat
  /-- `time-minute`. -/
  minute : Nat
  /-- `time-second`. -/
  second : Nat
  /-- The digits of `time-secfrac`, empty when absent. -/
  frac : List Char
  /-- `time-offset`. -/
  offset : Offset
  deriving DecidableEq, Repr

/-- `time-offset = "Z" / time-numoffset`, then end of input. -/
def parseOffset : List Char → Option Offset
  | ['Z'] => some .utc
  | ['z'] => some .utc
  | [s, h1, h2, ':', m1, m2] =>
    if (s == '+' || s == '-') && isDigit h1 && isDigit h2 && isDigit m1 && isDigit m2 then
      let h := digitsVal [h1, h2]
      let m := digitsVal [m1, m2]
      if h ≤ 23 ∧ m ≤ 59 then some (.num (s == '-') h m) else none
    else none
  | _ => none

/-- `[time-secfrac] time-offset`, where `time-secfrac = "." 1*DIGIT`. -/
def parseTail : List Char → Option (List Char × Offset)
  | '.' :: rest =>
    let ds := rest.takeWhile isDigit
    if ds.isEmpty then none else (parseOffset (rest.dropWhile isDigit)).map (fun o => (ds, o))
  | rest => (parseOffset rest).map (fun o => ([], o))

/-- Parse a section 5.6 `date-time` with the section 5.7 restrictions, except that second `60`
is accepted on any date (the leap-second note in the module docstring). -/
def parse (s : List Char) : Option DateTime :=
  if (List.range 19).all (fun k => fixedClass k (s.getD k ' ')) then
    let n (a b : Nat) := digitsVal ((s.drop a).take (b - a))
    let y := n 0 4
    let mo := n 5 7
    let d := n 8 10
    let h := n 11 13
    let mi := n 14 16
    let se := n 17 19
    if 1 ≤ mo ∧ mo ≤ 12 ∧ 1 ≤ d ∧ d ≤ maxMday y mo ∧ h ≤ 23 ∧ mi ≤ 59 ∧ se ≤ 60 then
      (parseTail (s.drop 19)).map (fun (f, o) => ⟨y, mo, d, h, mi, se, f, o⟩)
    else none
  else none

/-- `parse` accepts `s`: `s` is a `date-time`, with second `60` accepted on any date. -/
def isDateTime (s : List Char) : Bool := (parse s).isSome

/-- Leap days in years `1 ..= n` of the proleptic Gregorian calendar for `n ≥ 0`; for `n < 0` it is
the floor-division extension, whose differences still count the leap years between two ends. -/
def leapsThrough (n : Int) : Int := n / 4 - n / 100 + n / 400

/-- Days before month `m` (1-based) in a common year. -/
def daysBeforeMonth (m : Nat) : Nat :=
  [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334].getD (m - 1) 0

/-- Oracle 1: days from 1970-01-01 to `y-m-d`, by counting days in whole years and months. -/
def daysFromCivil (y m d : Nat) : Int :=
  365 * ((y : Int) - 1970) + (leapsThrough ((y : Int) - 1) - leapsThrough 1969) +
    (daysBeforeMonth m : Int) + (if m > 2 ∧ isLeap y then 1 else 0) + ((d : Int) - 1)

/-- Oracle 2: the civil date of day `z` since 1970-01-01, by 400-year eras with a March-based
year, written independently of `daysFromCivil` and checked against it on sample dates in
`Examples/Spec.lean` (no inverse theorem is claimed). Returns `(year, month, day)`. Adapted from
`civil_from_days` in Howard Hinnant, "chrono-Compatible Low-Level Date Algorithms"
(public domain; https://howardhinnant.github.io/date_algorithms.html), with the same constants. -/
def civilFromDays (z : Int) : Int × Nat × Nat :=
  let z := z + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if m ≤ 2 then 1 else 0)
  (y, m.toNat, d.toNat)

/-- Section 4.2: the offset in seconds ("local time minus UTC"). -/
def Offset.seconds : Offset → Int
  | .utc => 0
  | .num neg h m => (if neg then -1 else 1) * ((h : Int) * 3600 + (m : Int) * 60)

/-- An instant, as a leap-free coordinate and a leap flag. `count * 10^-scale` seconds is the
position of the instant on a clock that gives every UTC day 86400 seconds: days since 1970-01-01
times 86400 plus the UTC time of day. That clock does not count inserted leap seconds, so the
coordinate is not the time elapsed since 1970-01-01T00:00:00Z (Appendix D lists 22 leap seconds
through 1998-12-31). `leap` marks an instant inside an inserted leap second (section 5.7: second
`60`), whose coordinate is that of the same point of second `59` of the same minute. -/
structure Instant where
  /-- The leap-free coordinate, in units of `10^-scale` seconds. -/
  count : Int
  /-- The number of decimal places of `count`. -/
  scale : Nat
  /-- Whether the instant is inside a leap second. -/
  leap : Bool
  deriving DecidableEq, Repr

/-- Whether two instants are the same: equal leap flags and equal coordinates, whatever their
scales. -/
def Instant.sameAs (a b : Instant) : Bool :=
  a.leap == b.leap && a.count * (10 : Int) ^ b.scale == b.count * (10 : Int) ^ a.scale

/-- The instant a `date-time` names, at the scale of its `time-secfrac` digits: the leap-free
coordinate of its UTC date and time (section 4.2: UTC = local time minus the offset) and its leap
flag. Second `60` gets the coordinate of second `59` and is marked `leap`. -/
def denote (dt : DateTime) : Instant :=
  let localSecs := daysFromCivil dt.year dt.month dt.day * 86400 + (dt.hour : Int) * 3600 +
    (dt.minute : Int) * 60 + (min dt.second 59 : Nat)
  ⟨(localSecs - dt.offset.seconds) * (10 : Int) ^ dt.frac.length + (digitsVal dt.frac : Int),
    dt.frac.length, dt.second == 60⟩

/-- `s` is a `date-time` with exactly `p` fraction digits, outside a leap second, whose instant
has the leap-free coordinate `count * 10^-p` seconds (`Instant`). The coordinate does not count
leap seconds, so `count` is not the time elapsed since 1970-01-01T00:00:00Z. -/
def conforms (p : Nat) (count : Int) (s : List Char) : Bool :=
  match parse s with
  | some dt => (denote dt).scale == p && !(denote dt).leap && decide ((denote dt).count = count)
  | none => false

end Rfc3339
