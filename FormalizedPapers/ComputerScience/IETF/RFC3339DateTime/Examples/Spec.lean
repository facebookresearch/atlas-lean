/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3339DateTime.Spec

/-!
# RFC 3339 examples

The section 5.8 examples, the section 5.7 restrictions at their boundaries, grammar edges, and the
two calendar oracles on sample dates. Every example is checked by the kernel.
-/

set_option autoImplicit false

namespace Rfc3339.Examples

open Rfc3339

/-- Whether two strings parse as `date-time`s naming the same instant. -/
def same (s t : String) : Option Bool := do
  let a ← parse s.toList
  let b ← parse t.toList
  pure ((denote a).sameAs (denote b))

/-! ## Section 5.8 -/

example : isDateTime "1985-04-12T23:20:50.52Z".toList = true := by decide
example : isDateTime "1996-12-19T16:39:57-08:00".toList = true := by decide
example : isDateTime "1990-12-31T23:59:60Z".toList = true := by decide
example : isDateTime "1990-12-31T15:59:60-08:00".toList = true := by decide
example : isDateTime "1937-01-01T12:00:27.87+00:20".toList = true := by decide

/-- "1996-12-19T16:39:57-08:00" names the same instant as "1996-12-20T00:39:57Z". -/
example : same "1996-12-19T16:39:57-08:00" "1996-12-20T00:39:57Z" = some true := by decide

/-- The two leap-second examples name the same instant. -/
example : same "1990-12-31T23:59:60Z" "1990-12-31T15:59:60-08:00" = some true := by decide

/-- "1985-04-12T23:20:50.52Z" has the leap-free coordinate 482196050.52 seconds (in hundredths):
5580 days of 86400 seconds plus 84050.52 seconds. The twelve leap seconds that Appendix D lists
before that date (1972-06-30 to 1983-06-30) are not counted, so this is not the time elapsed
since the epoch. -/
example : (parse "1985-04-12T23:20:50.52Z".toList).map denote = some ⟨48219605052, 2, false⟩ := by
  decide

/-- The coordinate is leap-free: `1990-12-31T23:59:59Z` and `1991-01-01T00:00:00Z` are one second
apart on it, although the leap second `1990-12-31T23:59:60Z` (Appendix D) lies between them. The
leap second has the coordinate of `:59` and the `leap` flag. -/
example : (parse "1990-12-31T23:59:59Z".toList).map denote = some ⟨662687999, 0, false⟩ := by
  decide
example : (parse "1990-12-31T23:59:60Z".toList).map denote = some ⟨662687999, 0, true⟩ := by
  decide
example : (parse "1991-01-01T00:00:00Z".toList).map denote = some ⟨662688000, 0, false⟩ := by
  decide

/-- The scale does not change the instant: `.1` and `.10` seconds are the same instant. -/
example : same "1970-01-01T00:00:00.1Z" "1970-01-01T00:00:00.10Z" = some true := by decide

/-- Different instants stay apart across scales: `0.1` and `1` seconds after the epoch. -/
example : same "1970-01-01T00:00:00.1Z" "1970-01-01T00:00:01Z" = some false := by decide

/-- A leap second is its own instant: neither the second before it nor the next minute's first
second, at any scale. -/
example : same "1990-12-31T23:59:60Z" "1991-01-01T00:00:00Z" = some false := by decide
example : same "1990-12-31T23:59:60Z" "1990-12-31T23:59:59Z" = some false := by decide
example : same "1990-12-31T23:59:60.5Z" "1991-01-01T00:00:00.5Z" = some false := by decide
example : same "1990-12-31T23:59:60.50Z" "1990-12-31T15:59:60.5-08:00" = some true := by decide

/-- `conforms` fixes the scale: `0.5` seconds is 500 milliseconds. -/
example : conforms 3 500 "1970-01-01T00:00:00.500Z".toList = true := by decide
example : conforms 3 500 "1970-01-01T00:00:00.5Z".toList = false := by decide

/-- `conforms` takes the leap-free coordinate and excludes a leap second, even at the coordinate
of the second before it. -/
example : conforms 0 662688000 "1991-01-01T00:00:00Z".toList = true := by decide
example : conforms 0 662687999 "1990-12-31T23:59:59Z".toList = true := by decide
example : conforms 0 662687999 "1990-12-31T23:59:60Z".toList = false := by decide

/-! ## Section 5.7 restrictions -/

example : isDateTime "2023-02-29T00:00:00Z".toList = false := by decide
example : isDateTime "2024-02-29T00:00:00Z".toList = true := by decide
example : isDateTime "1900-02-29T00:00:00Z".toList = false := by decide
example : isDateTime "2000-02-29T00:00:00Z".toList = true := by decide
example : isDateTime "2024-04-31T00:00:00Z".toList = false := by decide
example : isDateTime "2024-01-01T24:00:00Z".toList = false := by decide
example : isDateTime "2024-01-01T00:60:00Z".toList = false := by decide
example : isDateTime "2024-01-01T00:00:61Z".toList = false := by decide
example : isDateTime "2024-01-01T00:00:00+24:00".toList = false := by decide

/-! ## Grammar edges -/

/-- `time-offset` is required. -/
example : isDateTime "2024-01-01T00:00:00".toList = false := by decide
/-- `time-secfrac` needs at least one digit. -/
example : isDateTime "2024-01-01T00:00:00.Z".toList = false := by decide
/-- `date-fullyear` is exactly four digits. -/
example : isDateTime "999-12-31T23:59:59Z".toList = false := by decide
example : isDateTime "10000-01-01T00:00:00Z".toList = false := by decide
/-- Section 5.6 note: `t` and `z` may be lowercase. -/
example : isDateTime "2024-01-01t00:00:00z".toList = true := by decide
/-- A reading choice: second 60 is accepted on any date (the leap-second table is not modeled). -/
example : isDateTime "2024-01-01T00:00:60Z".toList = true := by decide

/-! ## Calendar oracles -/

example : daysFromCivil 1970 1 1 = 0 := by decide
example : daysFromCivil 2000 3 1 = 11017 := by decide
example : daysFromCivil 1969 12 31 = -1 := by decide
example : daysFromCivil 1600 1 1 = -135140 := by decide
example : civilFromDays 0 = (1970, 1, 1) := by decide
example : civilFromDays 11017 = (2000, 3, 1) := by decide
example : civilFromDays (-1) = (1969, 12, 31) := by decide
example : civilFromDays (-135140) = (1600, 1, 1) := by decide
example : civilFromDays (daysFromCivil 9999 12 31) = (9999, 12, 31) := by decide
example : civilFromDays (daysFromCivil 2024 2 29) = (2024, 2, 29) := by decide

end Rfc3339.Examples
