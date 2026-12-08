/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5545ICalendar.Bytes
import FormalizedPapers.ComputerScience.IETF.RFC5545ICalendar.Spec.Calendar
import FormalizedPapers.ComputerScience.IETF.RFC5545ICalendar.Spec.Content
import FormalizedPapers.ComputerScience.IETF.RFC5545ICalendar.Spec.Recur

/-!
# Tests: RFC 5545 examples and boundaries

Every example is `decide`, `decide +kernel` or `rfl`, so the kernel re-runs it. The
century-scale searches at the end of the recurrence section are a `#guard`, which the
evaluator runs on every build.
-/

namespace Rfc5545Test

open Rfc5545
open scoped Rfc5545

/-! ## RFC 5545 §3.1 content lines -/

section Content
open Rfc5545.Spec.Content

/-- §3.1's own folding example, unfolded. -/
example : unfoldLines (octets ("DESCRIPTION:This is a lo\r\n ng description\r\n  that exists " ++
    "on a long line.")) =
    octets "DESCRIPTION:This is a long description that exists on a long line." := by
  decide +kernel

/-- A CRLF that is not followed by whitespace is not a fold. -/
example : unfoldLines (octets "A:1\r\nB:2") = octets "A:1\r\nB:2" := by decide +kernel

/-- A CRLF followed by HTAB is a fold as well. -/
example : unfoldLines (octets "A:lo\r\n\tng") = octets "A:long" := by decide +kernel

/-- Folding a long line keeps every physical line within 75 octets. -/
example :
    ((foldChunks 200 75 74 (octets (String.ofList (List.replicate 200 'x')))).map List.length) =
      [75, 74, 51] := by
  decide +kernel

/-- …and unfolding it gives the line back. -/
example : unfoldLines (fold (octets (String.ofList (List.replicate 200 'x')))) =
    octets (String.ofList (List.replicate 200 'x')) := by
  decide +kernel

/-- The §3.1 ATTENDEE example: a quoted parameter value holding a comma and a
colon is one value, and the property value keeps its own colons. -/
example : parse (octets "ATTENDEE;CN=\"Smith, John\";RSVP=TRUE:mailto:john@example.com") =
    some { name := octets "ATTENDEE",
           params := [{ name := octets "CN", values := [octets "Smith, John"] },
                      { name := octets "RSVP", values := [octets "TRUE"] }],
           value := octets "mailto:john@example.com" } := by
  decide +kernel

/-- A line with no colon is not a content line. -/
example : parse (octets "SUMMARY") = none := by decide +kernel

/-- A name outside `iana-token` is rejected. -/
example : parse (octets "SUM MARY:x") = none := by decide +kernel

/-- §3.3.11's example: a multi-line TEXT value. -/
example : decodeText (octets "Project XYZ Final Review\\nConference Room - 3B\\nCome Prepared.") =
    some (octets "Project XYZ Final Review\nConference Room - 3B\nCome Prepared.") := by
  decide +kernel

/-- §3.3.11 defines five escapes; `\\q` is not one of them. -/
example : decodeText (octets "a\\qb") = none := by decide +kernel

/-- A trailing backslash is not a TEXT value either. -/
example : decodeText (octets "a\\") = none := by decide +kernel

/-- §3.3.11 TSAFE-CHAR includes WSP, so a TEXT value may hold HTAB. -/
example : decodeText [0x09] = some [0x09] := by decide +kernel

end Content

/-! ## RFC 5545 §3.3.10 recurrence rules -/

section Recur
open Rfc5545.Spec.Recur

/-- §3.3.10's examples parse. -/
example : (parseRecur (octets "FREQ=DAILY;COUNT=10")).isSome = true := by decide +kernel
example : (parseRecur (octets "FREQ=MONTHLY;BYDAY=-1FR")).isSome = true := by decide +kernel
example : (parseRecur (octets "FREQ=YEARLY;INTERVAL=2;BYMONTH=1;BYDAY=SU,MO")).isSome = true := by
  decide +kernel
example : (parseRecur (octets "FREQ=WEEKLY;UNTIL=19971224T000000Z;WKST=SU;BYDAY=MO,WE,FR")).isSome =
    true := by decide +kernel

/-- UNTIL and COUNT together are forbidden. -/
example : parseRecur (octets "FREQ=DAILY;UNTIL=19971224T000000Z;COUNT=5") = none := by
  decide +kernel

/-- A repeated rule part is forbidden. -/
example : parseRecur (octets "FREQ=DAILY;INTERVAL=1;INTERVAL=2") = none := by decide +kernel

/-- An ordinal BYDAY is allowed only with MONTHLY or YEARLY. -/
example : parseRecur (octets "FREQ=WEEKLY;BYDAY=2MO") = none := by decide +kernel

/-- Ranges: BYMONTHDAY is 1 to 31 with an optional sign, and never zero. -/
example : parseRecur (octets "FREQ=MONTHLY;BYMONTHDAY=32") = none := by decide +kernel
example : parseRecur (octets "FREQ=MONTHLY;BYMONTHDAY=0") = none := by decide +kernel
example : (parseRecur (octets "FREQ=MONTHLY;BYMONTHDAY=-31")).isSome = true := by decide +kernel

/-- §3.3.5 and §3.3.12 name the designators in a DATE-TIME as LATIN CAPITAL LETTER T and LATIN
CAPITAL LETTER Z, and §3.1 leaves such a value case-sensitive: a lowercase `z` is not the UTC
designator, nor a lowercase `t` the time designator. -/
example : parseRecur (octets "FREQ=DAILY;UNTIL=19971224T000000z") = none := by decide +kernel
example : parseRecur (octets "FREQ=DAILY;UNTIL=19971224t000000Z") = none := by decide +kernel

/-- …while `Z` makes an UNTIL value UTC and its absence makes it floating. -/
example : parseUntil (octets "19971224T000000Z") = some (Until.utc ⟨1997, 12, 24⟩ 0) ∧
    parseUntil (octets "19971224T000000") = some (Until.floating ⟨1997, 12, 24⟩ 0) := by
  decide +kernel

/-- INTERVAL is a positive integer: `INTERVAL=0` matches `1*DIGIT` but is not well formed. -/
example : parseRecur (octets "FREQ=DAILY;INTERVAL=0") = none := by decide +kernel

/-- One value past each numeric range of §3.3.10 is rejected… -/
example : parseRecur (octets "FREQ=DAILY;BYSECOND=61") = none ∧
    parseRecur (octets "FREQ=DAILY;BYMINUTE=60") = none ∧
    parseRecur (octets "FREQ=DAILY;BYHOUR=24") = none ∧
    parseRecur (octets "FREQ=MONTHLY;BYDAY=54MO") = none ∧
    parseRecur (octets "FREQ=YEARLY;BYYEARDAY=367") = none ∧
    parseRecur (octets "FREQ=YEARLY;BYWEEKNO=54") = none ∧
    parseRecur (octets "FREQ=YEARLY;BYMONTH=13") = none ∧
    parseRecur (octets "FREQ=YEARLY;BYMONTH=0") = none ∧
    parseRecur (octets "FREQ=YEARLY;BYMONTH=1;BYSETPOS=367") = none := by
  decide +kernel

/-- …and the end of each range is accepted. -/
example : (parseRecur (octets ("FREQ=YEARLY;BYSECOND=60;BYMINUTE=59;BYHOUR=23;BYDAY=-53MO;" ++
      "BYMONTHDAY=-31;BYYEARDAY=-366;BYMONTH=12;BYSETPOS=366"))).isSome = true ∧
    (parseRecur (octets "FREQ=YEARLY;BYWEEKNO=-53")).isSome = true := by
  decide +kernel

/-- The parts §3.3.10 restricts by frequency: an ordinal BYDAY with YEARLY and BYWEEKNO,
BYMONTHDAY with WEEKLY, BYYEARDAY with DAILY, WEEKLY or MONTHLY, BYWEEKNO with anything but
YEARLY, and BYSETPOS without another BYxxx part. -/
example : parseRecur (octets "FREQ=YEARLY;BYWEEKNO=20;BYDAY=1MO") = none ∧
    parseRecur (octets "FREQ=WEEKLY;BYMONTHDAY=1") = none ∧
    parseRecur (octets "FREQ=DAILY;BYYEARDAY=1") = none ∧
    parseRecur (octets "FREQ=WEEKLY;BYYEARDAY=1") = none ∧
    parseRecur (octets "FREQ=MONTHLY;BYYEARDAY=1") = none ∧
    parseRecur (octets "FREQ=MONTHLY;BYWEEKNO=1") = none ∧
    parseRecur (octets "FREQ=MONTHLY;BYSETPOS=1") = none := by
  decide +kernel

/-- The same parts in the shapes §3.3.10 allows. -/
example : (parseRecur (octets "FREQ=YEARLY;BYWEEKNO=20;BYDAY=MO")).isSome = true ∧
    (parseRecur (octets "FREQ=YEARLY;BYYEARDAY=1")).isSome = true ∧
    (parseRecur (octets "FREQ=MONTHLY;BYDAY=MO,TU,WE,TH,FR;BYSETPOS=-1")).isSome = true := by
  decide +kernel

/-- Values the parser cannot produce but a `Recur` can hold are not well formed either: a
weekday outside MO–SU, a zero BYDAY ordinal, an UNTIL day that does not exist, an UNTIL time of
24:00:00, and an UNTIL year past `date-fullyear = 4DIGIT`. -/
example : wellFormed { freq := .daily, wkst := 8 } = false ∧
    wellFormed { freq := .daily, byDay := [⟨none, 0⟩] } = false ∧
    wellFormed { freq := .monthly, byDay := [⟨some 0, 1⟩] } = false ∧
    wellFormed { freq := .daily, until? := some (Until.date ⟨1997, 2, 29⟩) } = false ∧
    wellFormed { freq := .daily, until? := some (Until.utc ⟨1997, 12, 24⟩ 86400) } = false ∧
    wellFormed { freq := .daily, until? := some (Until.date ⟨10000, 1, 1⟩) } = false := by
  decide +kernel

/-- 09:00 on a given day, the start time of the §3.8.5.3 examples. -/
def at9 (y m d : Nat) : Instant := ⟨⟨y, m, d⟩, 9 * 3600⟩

/-- The next occurrence after `now` of the rule spelled `s`, for a series starting at `start`. -/
def nextOf (s : String) (start now : Instant) : Option Instant :=
  (parseRecur (octets s)).bind fun r => nextAfter r start now 80

/-- §3.3.10 spells COUNT as `1*DIGIT`: `COUNT=0` parses, and it bounds the set to no occurrence. -/
example : (parseRecur (octets "FREQ=DAILY;COUNT=0")).isSome = true ∧
    nextOf "FREQ=DAILY;COUNT=0" (at9 1997 9 2) (at9 1997 9 1) = none := by decide +kernel

/-- An instant outside the calendar (second 86400 of a day) has no next occurrence. -/
example : nextOf "FREQ=DAILY" ⟨⟨1997, 9, 2⟩, 86400⟩ (at9 1997 9 2) = none := by decide +kernel

/-- RFC 5545 dates end at 9999-12-31 (`date-fullyear = 4DIGIT`): from 9999-12-30 the second of
two daily occurrences is 9999-12-31, from 9999-12-31 there is no second one, and a DTSTART in
year 10000 has no occurrence at all. -/
example : nextOf "FREQ=DAILY;COUNT=2" (at9 9999 12 30) (at9 9999 12 30) = some (at9 9999 12 31) ∧
    nextOf "FREQ=DAILY;COUNT=2" (at9 9999 12 31) (at9 9999 12 31) = none ∧
    nextOf "FREQ=DAILY" (at9 10000 1 1) (at9 9999 12 31) = none := by
  decide +kernel

/-- §3.8.5.3 "Daily for 10 occurrences": the tenth is 1997-09-11 and there is no eleventh. -/
example : nextOf "FREQ=DAILY;COUNT=10" (at9 1997 9 2) (at9 1997 9 10) = some (at9 1997 9 11) ∧
    nextOf "FREQ=DAILY;COUNT=10" (at9 1997 9 2) (at9 1997 9 11) = none := by decide +kernel

/-- §3.8.5.3 "Every other day": INTERVAL=2. -/
example : nextOf "FREQ=DAILY;INTERVAL=2" (at9 1997 9 2) (at9 1997 9 2) = some (at9 1997 9 4) := by
  decide +kernel

/-- UNTIL is inclusive: 09:00 on 1997-09-04 is the last occurrence. -/
example : nextOf "FREQ=DAILY;UNTIL=19970904T090000Z" (at9 1997 9 2) (at9 1997 9 3) =
      some (at9 1997 9 4) ∧
    nextOf "FREQ=DAILY;UNTIL=19970904T090000Z" (at9 1997 9 2) (at9 1997 9 4) = none := by
  decide +kernel

/-- Weekly on Tuesday and Thursday, from Tuesday 1997-09-02. -/
example : nextOf "FREQ=WEEKLY;BYDAY=TU,TH" (at9 1997 9 2) (at9 1997 9 2) = some (at9 1997 9 4) ∧
    nextOf "FREQ=WEEKLY;BYDAY=TU,TH" (at9 1997 9 2) (at9 1997 9 4) = some (at9 1997 9 9) := by
  decide +kernel

/-- §3.8.5.3's WKST example: with INTERVAL=2 the second occurrence is 1997-08-10 when weeks
start on Monday and 1997-08-17 when they start on Sunday. -/
example : nextOf "FREQ=WEEKLY;INTERVAL=2;COUNT=4;BYDAY=TU,SU;WKST=MO" (at9 1997 8 5) (at9 1997 8 5) =
      some (at9 1997 8 10) ∧
    nextOf "FREQ=WEEKLY;INTERVAL=2;COUNT=4;BYDAY=TU,SU;WKST=SU" (at9 1997 8 5) (at9 1997 8 5) =
      some (at9 1997 8 17) := by
  decide +kernel

/-- A negative BYMONTHDAY counts from the end of the month, and a day a month lacks is skipped
(erratum 4271): the 31st after 1997-08-31 is 1997-10-31. -/
example : nextOf "FREQ=MONTHLY;BYMONTHDAY=-1" (at9 1997 9 30) (at9 1997 9 30) = some (at9 1997 10 31) ∧
    nextOf "FREQ=MONTHLY;BYMONTHDAY=31" (at9 1997 8 31) (at9 1997 8 31) = some (at9 1997 10 31) := by
  decide +kernel

/-- A rule with a part outside `expansionSupported` has no recurrence set here. -/
example : nextOf "FREQ=DAILY;BYHOUR=10" (at9 1997 9 2) (at9 1997 9 2) = none := by decide +kernel

/-- `nextAfter` refuses a rule that breaks a MUST of §3.3.10 however it was built, while the
same rule without the offending part has a next occurrence: WEEKLY with BYMONTHDAY… -/
example : nextAfter { freq := .weekly, byMonthDay := [1] } (at9 1997 9 2) (at9 1997 9 2) 80 = none ∧
    nextAfter { freq := .weekly } (at9 1997 9 2) (at9 1997 9 2) 80 = some (at9 1997 9 9) := by
  decide +kernel

/-- …INTERVAL=0… -/
example : nextAfter { freq := .daily, interval := 0 } (at9 1997 9 2) (at9 1997 9 1) 80 = none ∧
    nextAfter { freq := .daily, interval := 1 } (at9 1997 9 2) (at9 1997 9 1) 80 =
      some (at9 1997 9 2) := by
  decide +kernel

/-- …and COUNT beside UNTIL. -/
example :
    nextAfter { freq := .daily, count? := some 5, until? := some (Until.date ⟨1997, 12, 24⟩) }
        (at9 1997 9 2) (at9 1997 9 2) 80 = none ∧
    nextAfter { freq := .daily, count? := some 5 } (at9 1997 9 2) (at9 1997 9 2) 80 =
      some (at9 1997 9 3) := by
  decide +kernel

/-- `nextOf` with an explicit search horizon in days. -/
def nextWithin (horizon : Nat) (s : String) (start now : Instant) : Option Instant :=
  (parseRecur (octets s)).bind fun r => nextAfter r start now horizon

/- Century-scale searches, run by the evaluator: walking tens of thousands of days in the
kernel takes minutes. From 1996-02-29 a YEARLY rule next falls on 2104-02-29 after
2096-03-01, 39446 days in, because 2100 is not a leap year and §3.3.10 ignores the invalid
date 2100-02-29; and a 36525-day horizon from 2000-01-01 ends with 2099-12-31. -/
#guard nextWithin 40000 "FREQ=YEARLY" (at9 1996 2 29) (at9 2096 3 1) = some (at9 2104 2 29) ∧
  nextWithin 36525 "FREQ=DAILY" (at9 2000 1 1) (at9 2099 12 30) = some (at9 2099 12 31) ∧
  nextWithin 36525 "FREQ=DAILY" (at9 2000 1 1) (at9 2099 12 31) = none

/-- The day before 0001-01-01 has year 0, outside the calendar. -/
example : ¬ (Date.prev ⟨1, 1, 1⟩).valid := by decide

end Recur

end Rfc5545Test
