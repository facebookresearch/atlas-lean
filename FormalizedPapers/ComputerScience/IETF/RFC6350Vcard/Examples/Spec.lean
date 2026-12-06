/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC6350Vcard.Spec.Line
import FormalizedPapers.ComputerScience.IETF.RFC6350Vcard.Spec.Escape

/-! RFC 6350 examples and boundaries on the specification side. -/

namespace Rfc6350Test

open Rfc6350

/-- §3.2: the NOTE example folded three ways unfolds to one line. -/
example : unfold ["NOTE:This is a long descrip".toList, " tion that exists o".toList,
    " n a long line.".toList] = ["NOTE:This is a long description that exists on a long line.".toList] := by
  decide +kernel

example : unfold ["NOTE:This is a long description".toList, "  that exists on a long line.".toList] =
    ["NOTE:This is a long description that exists on a long line.".toList] := by
  decide +kernel

/-- A logical line whose first chunk is empty: its empty physical line ends the line before it,
so the next chunk may start with white space (`StartsLine`). -/
example : StartsLine [[], [' ']] := ⟨by decide, by decide⟩
example : unfold ((["A:1".toList] :: [[[], [' ']]]).flatMap foldChunks) = ["A:1".toList, [' ']] := by
  decide +kernel

/-- An empty physical line ends the logical line before it. -/
example : unfold ["A:1".toList, [], "B:2".toList] = ["A:1".toList, [], "B:2".toList] := by decide +kernel

/-- §3.3 content lines: group, parameters with several values, a quoted value. -/
example : parseLine "item1.TEL;TYPE=cell,voice;X-A=\"a:b\":+1 555".toList =
    some ⟨some "item1".toList, "TEL".toList,
      [⟨"TYPE".toList, ["cell".toList, "voice".toList]⟩, ⟨"X-A".toList, ["a:b".toList]⟩],
      "+1 555".toList⟩ := by decide +kernel

/-- A parameter without `=` is not RFC 6350. -/
example : parseLine "TEL;CELL:+1".toList = none := by decide +kernel

/-- An unbalanced DQUOTE makes the line invalid. -/
example : parseLine "TEL;X-A=\"q:+1".toList = none := by decide +kernel

/-- A control character in the value is not a VALUE-CHAR. -/
example : parseLine "NOTE:a\x01b".toList = none := by decide +kernel

/-- §3.4 escapes. -/
example : unescapeText "a\\,b\\;c\\\\d\\ne\\Nf".toList = some "a,b;c\\d\ne\nf".toList := by decide +kernel
example : unescapeText "a\\xb".toList = none := by decide +kernel
example : unescapeText "a\\".toList = none := by decide +kernel
example : escapeText "Doe; John\n".toList = "Doe\\; John\\n".toList := by decide +kernel

/-- §4: a raw COMMA and a control character are not `TEXT-CHAR`s; a raw SEMICOLON is. -/
example : unescapeText "a,b".toList = none := by decide +kernel
example : unescapeText "a\x01b".toList = none := by decide +kernel
example : unescapeText "a;b".toList = some "a;b".toList := by decide +kernel

/-- §3.4: an escaped SEMICOLON is never a field separator. -/
example : splitCompound "Public;John\\;Q.;;Rev.".toList =
    some [["Public".toList], ["John;Q.".toList], [[]], ["Rev.".toList]] := by decide +kernel

/-- §4 `list-component`: an unescaped COMMA separates values, an escaped one is literal. -/
example : splitCompound "Stevenson;John;Philip,Paul;Dr.;Jr.,M.D.,A.C.P.".toList =
    some [["Stevenson".toList], ["John".toList], ["Philip".toList, "Paul".toList], ["Dr.".toList],
      ["Jr.".toList, "M.D.".toList, "A.C.P.".toList]] := by decide +kernel
example : splitCompound "Philip,Paul".toList = some [["Philip".toList, "Paul".toList]] := by
  decide +kernel
example : splitCompound "Philip\\,Paul".toList = some [["Philip,Paul".toList]] := by
  decide +kernel
example : joinCompound [["Philip,Paul".toList]] = "Philip\\,Paul".toList := by decide +kernel

/-- §4, erratum 3377: a raw SEMICOLON is not a `COMPONENT-CHAR`. -/
example : splitValues "a;b".toList = none := by decide +kernel
example : splitValues "a\\;b,c".toList = some ["a;b".toList, "c".toList] := by decide +kernel

/-- §6.2.2 N example. -/
example : splitCompound "Public;John;Quinlan;Mr.;Esq.".toList =
    some [["Public".toList], ["John".toList], ["Quinlan".toList], ["Mr.".toList], ["Esq.".toList]] := by
  decide +kernel

end Rfc6350Test
