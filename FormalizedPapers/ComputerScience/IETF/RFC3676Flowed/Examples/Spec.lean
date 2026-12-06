/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3676Flowed.Spec
import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Bytes

/-!
# Tests: RFC 3676 reception (§4.1, §4.3–§4.5) and the §4.7 examples

Every check is `decide +kernel`, so the kernel re-runs it.
-/

namespace Rfc3676Test

open Jose

section Flowed
open Rfc3676.Flowed

/-- The RFC's blocks as lines, for the examples below. -/
def specLines (delsp : Bool) (lines : List (List UInt8)) : List (List UInt8) :=
  unflow delsp lines

/-- Quote-depth-wins (§4.5): the flowed line at depth 1 ends its paragraph because the
next line is deeper. -/
example : specLines false [octets ">a ", octets ">>b", octets ">>c"] =
    [octets ">a ", octets ">>b", octets ">>c"] := by
  decide +kernel

/-- With DelSp, the flowed line that quote-depth-wins leaves at the end of its paragraph has no
trailing space: §4.1 deletes it when the line is interpreted, and §4.5 only ends the paragraph. -/
example : specLines true [octets ">a ", octets ">>b"] = [octets ">a", octets ">>b"] := by
  decide +kernel

/-- A flowed line and the fixed line after it form one paragraph (§4.1); with DelSp the
soft-break space is deleted. -/
example : specLines false [octets "ab ", octets "cd"] = [octets "ab cd"] := by decide +kernel
example : specLines true [octets "ab ", octets "cd"] = [octets "abcd"] := by decide +kernel

/-- §4.3: a signature separator is neither flowed nor fixed and ends a
paragraph. -/
example : specLines false [octets "a ", octets "-- ", octets "b"] =
    [octets "a ", octets "-- ", octets "b"] := by decide +kernel

/-- §4.3 tests an unquoted line for a separator as it arrives, so a stuffed `" -- "` is a flowed
line with content `-- `; a quoted, stuffed `> -- ` is a separator. -/
example : specLines false [octets " -- ", octets "b", octets ">a ", octets "> -- ", octets ">c"] =
    [octets "-- b", octets ">a ", octets ">-- ", octets ">c"] := by decide +kernel

/-- §4.4: the stuffing space is deleted after the quote test, so a stuffed `>` is content at
depth 0, not a quote mark. -/
example : blocksOf ([octets " >not quoted"].map (analyze false)) =
    [{ depth := 0, content := octets ">not quoted" }] := by decide +kernel

/-- A stuffed `>` at depth 0 and a quoted line stay apart: `render` re-stuffs a content that
starts with `>`. -/
example : specLines false [octets " >a", octets ">a"] = [octets " >a", octets ">a"] := by
  decide +kernel

/-- §4.5's lines: `>> Exit, Stage Left` and `>>Exit, Stage Left` have quote depth two and
content `Exit, Stage Left`, while `> > Exit, Stage Left` has depth one and content
`> Exit, Stage Left`. -/
example : blocksOf ([octets ">> Exit, Stage Left", octets ">>Exit, Stage Left",
      octets "> > Exit, Stage Left"].map (analyze false)) =
    [{ depth := 2, content := octets "Exit, Stage Left" },
     { depth := 2, content := octets "Exit, Stage Left" },
     { depth := 1, content := octets "> Exit, Stage Left" }] := by decide +kernel

/-- §4.7's first example: three paragraphs, each a flowed line and a fixed line, separated by
empty fixed lines. Each soft break follows an existing space, so it is read with DelSp "no". -/
example : specLines false
    [octets "`Take some more tea,' the March Hare said to Alice, very ",
     octets "earnestly.",
     octets "",
     octets "`I've had nothing yet,' Alice replied in an offended tone, `so ",
     octets "I can't take more.'",
     octets "",
     octets "`You mean you can't take LESS,' said the Hatter: `it's very ",
     octets "easy to take MORE than nothing.'"] =
    [octets "`Take some more tea,' the March Hare said to Alice, very earnestly.",
     octets "",
     octets "`I've had nothing yet,' Alice replied in an offended tone, `so I can't take more.'",
     octets "",
     octets "`You mean you can't take LESS,' said the Hatter: `it's very easy to take MORE than nothing.'"] := by
  decide +kernel

/-- §4.7's quoting example: the depth-3 and depth-2 lines are fixed, and the depth-1 flowed
line joins the fixed line after it. -/
example : specLines false
    [octets ">>>Take some more tea.",
     octets ">>I've had nothing yet, so I can't take more.",
     octets ">You mean you can't take LESS, it's very easy to take ",
     octets ">MORE than nothing."] =
    [octets ">>>Take some more tea.",
     octets ">>I've had nothing yet, so I can't take more.",
     octets ">You mean you can't take LESS, it's very easy to take MORE than nothing."] := by
  decide +kernel

end Flowed

end Rfc3676Test
