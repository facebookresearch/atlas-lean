/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5545ICalendar.Bytes
import FormalizedPapers.ComputerScience.IETF.RFC5545ICalendar.Spec.Calendar

/-!
# RFC 5545 §3.3.10 recurrence rules

The RECUR value type: its grammar, the rules the ABNF states as MUSTs (FREQ
exactly once, UNTIL and COUNT never together, every other part at most once, the
numeric ranges, where a BYDAY ordinal is allowed), and the recurrence set for the
subset of rule parts formalized here (INTERVAL, COUNT, UNTIL,
BYDAY, BYMONTHDAY, WKST, and BYMONTH with DAILY). `nextAfter` expands only a rule
that `wellFormed` accepts, so a `Recur` built without the parser that breaks a MUST
has no recurrence set either.

Expansion is defined over the fixed-offset calendar of `Spec.Calendar`: an
occurrence keeps DTSTART's clock time, since none of BYHOUR, BYMINUTE or BYSECOND
is in the subset. §3.3.10's rule that an invalid date (February 30) is skipped and
not counted is part of `occursOnDate`.
-/

namespace Rfc5545.Spec.Recur

open Rfc5545

/-- The FREQ values of §3.3.10. -/
inductive Freq where
  /-- `SECONDLY`. -/ | secondly
  /-- `MINUTELY`. -/ | minutely
  /-- `HOURLY`. -/   | hourly
  /-- `DAILY`. -/    | daily
  /-- `WEEKLY`. -/   | weekly
  /-- `MONTHLY`. -/  | monthly
  /-- `YEARLY`. -/   | yearly
deriving DecidableEq, Repr

/-- One `weekdaynum`: an optional ordinal and a weekday. -/
structure ByDay where
  /-- The `[plus / minus] ordwk` part, absent for a plain weekday. -/
  ordinal : Option Int
  /-- The weekday, 1 (Monday) to 7 (Sunday). -/
  day : Weekday
deriving DecidableEq, Repr

/-- An `enddate`: a DATE, a floating DATE-TIME, or a UTC DATE-TIME. §3.3.10 requires
UTC whenever DTSTART is a UTC or zoned date-time. -/
inductive Until where
  /-- `UNTIL=<date>`, which bounds the series through the end of that date. -/
  | date (d : Date)
  /-- `UNTIL=<date-time>` without a `Z`, read in the event's own zone. -/
  | floating (d : Date) (sec : Nat)
  /-- `UNTIL=<date-time>Z`, an absolute instant. -/
  | utc (d : Date) (sec : Nat)
deriving DecidableEq, Repr

/-- A parsed RECUR value. -/
structure Recur where
  /-- `FREQ`, required. -/
  freq : Freq
  /-- `UNTIL`. -/
  until? : Option Until := none
  /-- `COUNT`. -/
  count? : Option Nat := none
  /-- `INTERVAL`, default 1. -/
  interval : Nat := 1
  /-- `BYSECOND`. -/
  bySecond : List Nat := []
  /-- `BYMINUTE`. -/
  byMinute : List Nat := []
  /-- `BYHOUR`. -/
  byHour : List Nat := []
  /-- `BYDAY`. -/
  byDay : List ByDay := []
  /-- `BYMONTHDAY`. -/
  byMonthDay : List Int := []
  /-- `BYYEARDAY`. -/
  byYearDay : List Int := []
  /-- `BYWEEKNO`. -/
  byWeekNo : List Int := []
  /-- `BYMONTH`. -/
  byMonth : List Nat := []
  /-- `BYSETPOS`. -/
  bySetPos : List Int := []
  /-- `WKST`, default Monday. -/
  wkst : Weekday := 1
deriving DecidableEq, Repr

/-- A date the RFC 5545 grammar can write: one that exists, with the four-digit year of
`date-fullyear = 4DIGIT` (§3.3.4), so 0001 through 9999 in this calendar. -/
def rfcDate (d : Date) : Bool := decide d.valid && d.y ≤ 9999

/-- The `enddate` of an UNTIL part is a value the grammar can write: an `rfcDate`, and for a
DATE-TIME a time of day below 24:00:00 (§3.3.12; second 60 is refused, see `parseUntil`).
`withinUntil` compares the bound as a day number or a stamp, which only means something for
such a value. -/
def untilValid : Until → Bool
  | Until.date d => rfcDate d
  | Until.floating d s => rfcDate d && s < 86400
  | Until.utc d s => rfcDate d && s < 86400

/-- What a RECUR value must satisfy beyond its record shape: the MUSTs of §3.3.10 (UNTIL and
COUNT are exclusive, INTERVAL is a positive integer, the numeric ranges hold, a BYDAY ordinal
appears only with MONTHLY or YEARLY, and not with YEARLY when BYWEEKNO is given, BYMONTHDAY is
not used with WEEKLY, BYYEARDAY not with DAILY, WEEKLY or MONTHLY, BYWEEKNO only with YEARLY,
BYSETPOS only beside another BYxxx part) and an UNTIL value the grammar can write
(`untilValid`). `parseRecur` checks it on every value it returns, and `nextAfter` expands only
values that satisfy it. -/
def wellFormed (r : Recur) : Bool :=
  !(r.until?.isSome && r.count?.isSome) &&
  r.until?.all untilValid &&
  1 ≤ r.interval &&
  r.bySecond.all (· ≤ 60) && r.byMinute.all (· ≤ 59) && r.byHour.all (· ≤ 23) &&
  r.byDay.all (fun b => 1 ≤ b.day && b.day ≤ 7 &&
    (match b.ordinal with
     | none => true
     | some o => 1 ≤ o.natAbs && o.natAbs ≤ 53 && o != 0)) &&
  r.byMonthDay.all (fun d => 1 ≤ d.natAbs && d.natAbs ≤ 31 && d != 0) &&
  r.byYearDay.all (fun d => 1 ≤ d.natAbs && d.natAbs ≤ 366 && d != 0) &&
  r.byWeekNo.all (fun w => 1 ≤ w.natAbs && w.natAbs ≤ 53 && w != 0) &&
  r.byMonth.all (fun m => 1 ≤ m && m ≤ 12) &&
  r.bySetPos.all (fun p => 1 ≤ p.natAbs && p.natAbs ≤ 366 && p != 0) &&
  -- A BYDAY ordinal is allowed only with MONTHLY or YEARLY, and not with
  -- YEARLY when BYWEEKNO is present (errata 1913 and 3779).
  (r.byDay.all (fun b => b.ordinal.isNone) ||
    ((r.freq == Freq.monthly || r.freq == Freq.yearly) &&
      (r.freq != Freq.yearly || r.byWeekNo.isEmpty))) &&
  -- "The BYMONTHDAY rule part MUST NOT be specified when the FREQ rule part is
  -- set to WEEKLY."
  (r.freq != Freq.weekly || r.byMonthDay.isEmpty) &&
  -- "The BYYEARDAY rule part MUST NOT be specified when the FREQ rule part is
  -- set to DAILY, WEEKLY, or MONTHLY."
  ((r.freq != Freq.daily && r.freq != Freq.weekly && r.freq != Freq.monthly) ||
    r.byYearDay.isEmpty) &&
  -- "BYWEEKNO ... MUST NOT be used when the FREQ rule part is set to anything
  -- other than YEARLY."
  (r.freq == Freq.yearly || r.byWeekNo.isEmpty) &&
  -- "[BYSETPOS] MUST only be used in conjunction with another BYxxx rule part."
  (r.bySetPos.isEmpty || !(r.bySecond.isEmpty && r.byMinute.isEmpty && r.byHour.isEmpty &&
    r.byDay.isEmpty && r.byMonthDay.isEmpty && r.byYearDay.isEmpty && r.byWeekNo.isEmpty &&
    r.byMonth.isEmpty)) &&
  1 ≤ r.wkst && r.wkst ≤ 7


/-! ## The RECUR grammar (§3.3.10) -/

/-- ABNF string literals are case-insensitive, and §3.1 says enumerated values are
too, so rule-part names and keyword values are matched without case. The `T` and `Z`
designators of an UNTIL DATE-TIME are ABNF literals too, but §3.3.5 and §3.3.12 name
their capital letters and they are no enumerated value, so `parseUntil` matches them
exactly. -/
abbrev kw (s : List UInt8) (lit : String) : Bool := uppercase s == octets lit

/-- `freq`. -/
def parseFreq (v : List UInt8) : Option Freq :=
  if kw v "SECONDLY" then some Freq.secondly
  else if kw v "MINUTELY" then some Freq.minutely
  else if kw v "HOURLY" then some Freq.hourly
  else if kw v "DAILY" then some Freq.daily
  else if kw v "WEEKLY" then some Freq.weekly
  else if kw v "MONTHLY" then some Freq.monthly
  else if kw v "YEARLY" then some Freq.yearly
  else none

/-- `1*DIGIT`: digits only, no sign. -/
def parseDigits (v : List UInt8) : Option Nat :=
  if v.isEmpty || !v.all isDigit then none else some (digitsValue v)

/-- `1*<width>DIGIT`: the ABNF gives each numeric rule part a maximum width
(`1*2DIGIT` for seconds, minutes, hours, week and month-day numbers, `1*3DIGIT`
for year days), so a padded value such as `001` is not that production. -/
def parseDigitsWidth (width : Nat) (v : List UInt8) : Option Nat :=
  if v.length > width then none else parseDigits v

/-- `[plus / minus] <digits>` with the same width bound on the digits. -/
def parseSignedWidth (width : Nat) (v : List UInt8) : Option Int :=
  match v with
  | 0x2b :: ds => (parseDigitsWidth width ds).map (fun n => (n : Int))
  | 0x2d :: ds => (parseDigitsWidth width ds).map (fun n => -(n : Int))
  | ds => (parseDigitsWidth width ds).map (fun n => (n : Int))

/-- `[plus / minus] <digits>`. -/
def parseSigned (v : List UInt8) : Option Int :=
  match v with
  | 0x2b :: ds => (parseDigits ds).map (fun n => (n : Int))
  | 0x2d :: ds => (parseDigits ds).map (fun n => -(n : Int))
  | ds => (parseDigits ds).map (fun n => (n : Int))

/-- `weekday`. -/
def parseWeekday (v : List UInt8) : Option Weekday :=
  if kw v "MO" then some 1 else if kw v "TU" then some 2 else if kw v "WE" then some 3
  else if kw v "TH" then some 4 else if kw v "FR" then some 5 else if kw v "SA" then some 6
  else if kw v "SU" then some 7 else none

/-- `weekdaynum = [[plus / minus] ordwk] weekday`. -/
def parseByDay (v : List UInt8) : Option ByDay :=
  if v.length < 2 then none
  else
    let w := v.drop (v.length - 2)
    let o := v.take (v.length - 2)
    match parseWeekday w with
    | none => none
    | some d =>
      if o.isEmpty then some { ordinal := none, day := d }
      else match parseSignedWidth 2 o with
        | none => none
        | some n => if n == 0 then none else some { ordinal := some n, day := d }

/-- A `date` value: eight digits that name a day that exists. -/
def parseDate (v : List UInt8) : Option Date :=
  if v.length == 8 && v.all isDigit then
    let y := digitsValue (v.take 4)
    let m := digitsValue ((v.drop 4).take 2)
    let d := digitsValue (v.drop 6)
    let t : Date := ⟨y, m, d⟩
    if t.valid then some t else none
  else none

/-- A `date-time` value: `<date>T<hhmmss>` with an optional trailing `Z`. §3.3.5 and §3.3.12 name
the time designator LATIN CAPITAL LETTER T and the UTC designator LATIN CAPITAL LETTER Z, and §3.1
makes property values other than names and enumerated values case-sensitive, so both octets are
matched exactly: `t` is no time designator and `z` no UTC designator. -/
def parseUntil (v : List UInt8) : Option Until :=
  match parseDate v with
  | some d => some (Until.date d)
  | none =>
    let utc := v.getLast? == some 0x5a
    let body := if utc then v.dropLast else v
    if body.length == 15 && body[8]? == some 0x54 then
      match parseDate (body.take 8) with
      | none => none
      | some d =>
        let hms := body.drop 9
        if !hms.all isDigit then none
        else
          let h := digitsValue (hms.take 2)
          let mi := digitsValue ((hms.drop 2).take 2)
          let s := digitsValue (hms.drop 4)
          -- `time-second` admits 60 for a leap second, which this calendar's
          -- 86400-second day cannot represent: folding it onto the next
          -- midnight would make `withinUntil` include an instant after the
          -- bound, so the parser refuses it instead (COVERAGE.md).
          if h ≤ 23 && mi ≤ 59 && s ≤ 59 then
            let sec := h * 3600 + mi * 60 + s
            some (if utc then Until.utc d sec else Until.floating d sec)
          else none
    else none

/-- Parse a RECUR value: rule parts separated by semicolons, each `NAME=VALUE`,
each name at most once, FREQ required. The result is `none` for anything the
grammar rejects; `wellFormed` states the MUSTs that the grammar text adds. -/
def parseRecur (v : List UInt8) : Option Recur := Id.run do
  let parts := splitBy semi v
  let mut seen : List (List UInt8) := []
  let mut r : Recur := { freq := Freq.daily }
  let mut freqSeen := false
  let mut ok := true
  for part in parts do
    match splitLimit2 eq part with
    | [name, value] =>
      let n := uppercase name
      if seen.contains n then ok := false
      else
        seen := n :: seen
        if n == octets "FREQ" then
          match parseFreq value with
          | some f => r := { r with freq := f }; freqSeen := true
          | none => ok := false
        else if n == octets "UNTIL" then
          match parseUntil value with
          | some u => r := { r with until? := some u }
          | none => ok := false
        else if n == octets "COUNT" then
          match parseDigits value with
          | some c => r := { r with count? := some c }
          | none => ok := false
        else if n == octets "INTERVAL" then
          match parseDigits value with
          | some i => r := { r with interval := i }
          | none => ok := false
        else if n == octets "WKST" then
          match parseWeekday value with
          | some w => r := { r with wkst := w }
          | none => ok := false
        else if n == octets "BYDAY" then
          let vs := (splitBy comma value).map parseByDay
          if vs.any Option.isNone || vs.isEmpty then ok := false
          else r := { r with byDay := vs.filterMap id }
        else if n == octets "BYMONTHDAY" then
          let vs := (splitBy comma value).map (parseSignedWidth 2)
          if vs.any Option.isNone || vs.isEmpty then ok := false
          else r := { r with byMonthDay := vs.filterMap id }
        else if n == octets "BYMONTH" then
          let vs := (splitBy comma value).map (parseDigitsWidth 2)
          if vs.any Option.isNone || vs.isEmpty then ok := false
          else r := { r with byMonth := vs.filterMap id }
        else if n == octets "BYSETPOS" then
          let vs := (splitBy comma value).map (parseSignedWidth 3)
          if vs.any Option.isNone || vs.isEmpty then ok := false
          else r := { r with bySetPos := vs.filterMap id }
        else if n == octets "BYYEARDAY" then
          let vs := (splitBy comma value).map (parseSignedWidth 3)
          if vs.any Option.isNone || vs.isEmpty then ok := false
          else r := { r with byYearDay := vs.filterMap id }
        else if n == octets "BYWEEKNO" then
          let vs := (splitBy comma value).map (parseSignedWidth 2)
          if vs.any Option.isNone || vs.isEmpty then ok := false
          else r := { r with byWeekNo := vs.filterMap id }
        else if n == octets "BYHOUR" then
          let vs := (splitBy comma value).map (parseDigitsWidth 2)
          if vs.any Option.isNone || vs.isEmpty then ok := false
          else r := { r with byHour := vs.filterMap id }
        else if n == octets "BYMINUTE" then
          let vs := (splitBy comma value).map (parseDigitsWidth 2)
          if vs.any Option.isNone || vs.isEmpty then ok := false
          else r := { r with byMinute := vs.filterMap id }
        else if n == octets "BYSECOND" then
          let vs := (splitBy comma value).map (parseDigitsWidth 2)
          if vs.any Option.isNone || vs.isEmpty then ok := false
          else r := { r with bySecond := vs.filterMap id }
        else ok := false
    | _ => ok := false
  if ok && freqSeen && wellFormed r then some r else none

/-! ## The recurrence set of the supported subset -/

/-- The monotone month index of a date, used for MONTHLY interval arithmetic. -/
def monthIndex (t : Date) : Int := (t.y : Int) * 12 + (t.m : Int)

/-- The day number of the WKST-week that contains `t`: the most recent `wkst`
weekday at or before `t` (§3.3.10's week definition). -/
def weekStart (wkst : Weekday) (t : Date) : Int :=
  (t.dayNumber : Int) - (((t.dow + 7 - wkst) % 7 : Nat) : Int)

/-- The day-of-month values a BYMONTHDAY list resolves to in one month: a negative
value counts back from the end, and a value that does not exist that month is
dropped (§3.3.10). -/
def monthDaysOf (byMonthDay : List Int) (y m : Nat) : List Nat :=
  let dim := daysInMonth y m
  (byMonthDay.filterMap (fun d =>
    if d > 0 then (if d.natAbs ≤ dim then some d.natAbs else none)
    else if d < 0 then
      (if d.natAbs ≤ dim then some (dim - d.natAbs + 1) else none)
    else none)).eraseDups

/-- Every day of month `m` of year `y` that falls on `w`, ascending. -/
def weekdayDays (y m : Nat) (w : Weekday) : List Nat :=
  let dim := daysInMonth y m
  let firstDow := (Date.mk y m 1).dow
  let first := 1 + (w + 7 - firstDow) % 7
  (List.range dim).filterMap (fun i =>
    let d := first + 7 * i
    if d ≤ dim then some d else none)

/-- The day-of-month values one BYDAY entry resolves to in a month: a plain weekday
gives every such day, and an ordinal selects one of them, counting from the end
when negative. -/
def byDayDaysOne (b : ByDay) (y m : Nat) : List Nat :=
  let occs := weekdayDays y m b.day
  match b.ordinal with
  | none => occs
  | some o =>
    if o > 0 then (occs[o.natAbs - 1]?).toList
    else ((occs.reverse)[o.natAbs - 1]?).toList

/-- The day-of-month values a BYDAY list resolves to in a month. -/
def byDayDays (byDay : List ByDay) (y m : Nat) : List Nat :=
  (byDay.flatMap (fun b => byDayDaysOne b y m)).eraseDups

/-- The days of month `m` of year `y` a MONTHLY rule occurs on. §3.3.10 expands
BYMONTHDAY and BYDAY and then limits one by the other when both are present. -/
def monthlyDays (r : Recur) (start : Date) (y m : Nat) : List Nat :=
  match r.byMonthDay, r.byDay with
  | [], [] => if start.d ≤ daysInMonth y m then [start.d] else []
  | md, [] => monthDaysOf md y m
  | [], bd => byDayDays bd y m
  | md, bd => (monthDaysOf md y m).filter (fun d => (byDayDays bd y m).contains d)

/-- Whether `t`'s date is in the recurrence set of `r` from `start`, ignoring UNTIL
and COUNT (which bound the set) and the clock time (which is DTSTART's). The
supported subset covers DAILY, WEEKLY, MONTHLY and YEARLY. -/
def occursOnDate (r : Recur) (start t : Date) : Bool :=
  -- §3.3.10: "Recurrence instances ... that are invalid dates ... are ignored
  -- and not counted as part of the recurrence set." A date past 9999-12-31 has
  -- no `date-fullyear = 4DIGIT` (§3.3.4), so it is no instance either.
  if !rfcDate t then false
  else if (t.dayNumber : Int) < (start.dayNumber : Int) then false
  else
    match r.freq with
    | Freq.daily =>
      -- BYDAY limits a DAILY rule (§3.3.10's table): only the listed weekdays
      -- survive, and the ordinals it may not carry are irrelevant here.
      ((t.dayNumber : Int) - (start.dayNumber : Int)) % (r.interval : Int) == 0 &&
        (r.byDay.isEmpty || r.byDay.any (fun b => b.day == t.dow)) &&
        (r.byMonth.isEmpty || r.byMonth.contains t.m) &&
        (r.byMonthDay.isEmpty || (monthDaysOf r.byMonthDay t.y t.m).contains t.d)
    | Freq.weekly =>
      -- Weeks are WKST weeks (§3.3.10: "The WKST rule part specifies the day on
      -- which the workweek starts"), which is what makes INTERVAL > 1 depend on
      -- it.
      let ws := weekStart r.wkst start
      let wt := weekStart r.wkst t
      (wt - ws) % (7 * (r.interval : Int)) == 0 &&
        (if r.byDay.isEmpty then t.dow == start.dow
         else r.byDay.any (fun b => b.ordinal.isNone && b.day == t.dow))
    | Freq.monthly =>
      (monthIndex t - monthIndex start) % (r.interval : Int) == 0 &&
        (monthlyDays r start t.y t.m).contains t.d
    | Freq.yearly =>
      -- This subset covers only DTSTART's own month and day for
      -- YEARLY; `expansionSupported` names that boundary.
      ((t.y : Int) - (start.y : Int)) % (r.interval : Int) == 0 &&
        t.m == start.m && t.d == start.d
    | _ => false

/-- The rule shapes `occursOnDate` covers: the frequencies with an engine, and
only the BY parts each of them expands or limits. A rule outside this set has a
recurrence set this package does not define. -/
def expansionSupported (r : Recur) : Bool :=
  r.bySecond.isEmpty && r.byMinute.isEmpty && r.byHour.isEmpty &&
  r.byYearDay.isEmpty && r.byWeekNo.isEmpty && r.bySetPos.isEmpty &&
  (match r.freq with
   | Freq.daily => r.byDay.all (fun b => b.ordinal.isNone)
   | Freq.weekly => r.byDay.all (fun b => b.ordinal.isNone) && r.byMonth.isEmpty
   | Freq.monthly => r.byMonth.isEmpty
   | Freq.yearly => r.byDay.isEmpty && r.byMonthDay.isEmpty && r.byMonth.isEmpty
   | _ => false)

/-- The instant of the occurrence on date `d` for a series starting at `start`. -/
def occurrenceAt (start : Instant) (d : Date) : Instant := { date := d, sec := start.sec }

/-- Whether an instant is inside the UNTIL bound (§3.3.10: UNTIL is inclusive; a
DATE value bounds through the end of that day). -/
def withinUntil (u : Option Until) (t : Instant) : Bool :=
  match u with
  | none => true
  | some (Until.date d) => t.date.dayNumber ≤ d.dayNumber
  | some (Until.floating d s) => t.stamp ≤ (Instant.mk d s).stamp
  | some (Until.utc d s) => t.stamp ≤ (Instant.mk d s).stamp

/-- Candidate occurrence dates at or after `start`, generated day by day within a
bound. The bound makes the generator total; it is large enough for every test and
relation in this package. `Date.daysFrom` walks the horizon with one `Date.next` per
day, so building the candidates is linear in the horizon (`candidates_eq` restates
them as shifts of `start` by each day count). -/
def candidates (r : Recur) (start : Date) (horizon : Nat) : List Date :=
  -- §3.3.10: "The DTSTART property value always counts as the first
  -- occurrence", whether or not it satisfies the BY parts.
  let generated := (start.daysFrom horizon).filter (fun d => occursOnDate r start d)
  start :: generated.filter (fun d => d != start)

/-- The candidates are `start` followed by the shifts of `start` by `0, 1, …, horizon - 1`
days that are occurrences other than `start` itself. -/
theorem candidates_eq (r : Recur) (start : Date) (horizon : Nat) :
    candidates r start horizon =
      start :: ((((List.range horizon).map start.addDaysNat).filter
        (fun d => occursOnDate r start d)).filter (fun d => d != start)) := by
  simp only [candidates, Date.daysFrom_eq_map_addDaysNat]

/-- A candidate is `start` or a date `occursOnDate` accepts. -/
theorem mem_candidates {r : Recur} {start d : Date} {horizon : Nat}
    (h : d ∈ candidates r start horizon) : d = start ∨ occursOnDate r start d = true := by
  simp only [candidates, List.mem_cons, List.mem_filter] at h
  rcases h with h | ⟨⟨_, ho⟩, _⟩
  · exact Or.inl h
  · exact Or.inr ho

/-- A date `occursOnDate` accepts is one RFC 5545 can write. -/
theorem rfcDate_of_occursOnDate {r : Recur} {start t : Date}
    (h : occursOnDate r start t = true) : rfcDate t = true := by
  cases ht : rfcDate t
  · simp [occursOnDate, ht] at h
  · rfl

/-- The occurrence strictly after `now` with the least stamp, searched within
`horizon` days of `start`; `none` when the rule has no further occurrence there.
COUNT bounds the set to its first `count` occurrences (DTSTART counts as the
first), and UNTIL bounds it inclusively; `COUNT=0` bounds it to no occurrence. A rule
that is not `wellFormed` or lies outside `expansionSupported`, a `start` or `now` that
is not a valid instant, or a `start` whose date is not an `rfcDate`, gives `none`. -/
def nextAfter (r : Recur) (start now : Instant) (horizon : Nat) : Option Instant :=
  if !wellFormed r || !expansionSupported r || !decide start.valid || !rfcDate start.date ||
      !decide now.valid then none else
  let all := ((candidates r start.date horizon).map (occurrenceAt start)).filter
    (fun i => withinUntil r.until? i)
  let bounded := match r.count? with
    | none => all
    | some c => all.take c
  bounded.find? (fun i => now.stamp < i.stamp)

/-- A rule that breaks a MUST of §3.3.10 (`wellFormed`) has no next occurrence, however it
was built. -/
theorem nextAfter_eq_none_of_not_wellFormed {r : Recur} (h : wellFormed r = false)
    (start now : Instant) (horizon : Nat) : nextAfter r start now horizon = none := by
  simp only [nextAfter, h, Bool.not_false, Bool.true_or, ↓reduceIte]

/-- Every occurrence `nextAfter` returns falls on a date RFC 5545 can write: DTSTART is
checked, and every other candidate passed `occursOnDate`. -/
theorem rfcDate_of_nextAfter {r : Recur} {start now i : Instant} {horizon : Nat}
    (h : nextAfter r start now horizon = some i) : rfcDate i.date = true := by
  unfold nextAfter at h
  split at h
  · cases h
  · rename_i hg
    have hs : rfcDate start.date = true := by
      cases hrd : rfcDate start.date
      · simp [hrd] at hg
      · rfl
    have hall : ∀ j ∈ ((candidates r start.date horizon).map (occurrenceAt start)).filter
        (fun i => withinUntil r.until? i), rfcDate j.date = true := by
      intro j hj
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hj).1
      rcases mem_candidates hd with rfl | ho
      · exact hs
      · exact rfcDate_of_occursOnDate ho
    cases hc : r.count? with
    | none =>
      simp only [hc] at h
      exact hall i (List.mem_of_find?_eq_some h)
    | some c =>
      simp only [hc] at h
      exact hall i (List.mem_of_mem_take (List.mem_of_find?_eq_some h))

end Rfc5545.Spec.Recur
