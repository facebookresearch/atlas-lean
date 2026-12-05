/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Octets

/-!
# Line parsing and groups

The default syntax is the published ABNF. `exampleSyntax` separately admits the leading
wildcard required by section 5.1. `lenientSyntax` also admits a BOM and a final unterminated
line. Malformed lines are skipped transparently; extensions never change group boundaries.
-/

set_option autoImplicit false

namespace Robots

/-- Explicit parser choices where published grammar and deployed practice can differ. -/
structure SyntaxPolicy where
  /-- Accept patterns that start with `*`, as the §5.1 example does. -/
  leadingWildcard : Bool := false
  /-- Accept a last line without a line terminator. -/
  finalUnterminatedLine : Bool := false
  /-- Accept a complete UTF-8 byte order mark at the start of the file. -/
  initialBOM : Bool := false
  deriving DecidableEq, Repr

/-- The grammar as printed in section 2.2, without adopting reported errata. -/
def publishedSyntax : SyntaxPolicy := {}

/-- The leading-wildcard interpretation explicitly used by section 5.1 (reported erratum 7995). -/
def exampleSyntax : SyntaxPolicy := { leadingWildcard := true }

/-- An explicitly lenient profile; this is not a claim that the ABNF permits BOM/EOF leniency. -/
def lenientSyntax : SyntaxPolicy :=
  { leadingWildcard := true, finalUnterminatedLine := true, initialBOM := true }

/-- Parsed allow/disallow record. An empty pattern remains present for group boundaries. -/
structure Rule where
  /-- `true` for an allow rule, `false` for a disallow rule. -/
  allow : Bool
  /-- The path pattern, as octets. -/
  pattern : List UInt8
  deriving DecidableEq, Repr

/-- A maximal sequence of user-agent lines and the rules following them. -/
structure Group where
  /-- The values of the group's user-agent lines, as octets. -/
  agents : List (List UInt8)
  /-- The group's rules, in file order. -/
  rules : List Rule
  deriving DecidableEq, Repr

/-- Line classification, retaining malformed lines and ignored extensions as distinct cases. -/
inductive Record where
  | agent (name : List UInt8)
  | rule (value : Rule)
  | blank
  | other
  | malformed
  deriving DecidableEq, Repr

private def trimWS (bs : List UInt8) : List UInt8 :=
  ((bs.dropWhile isWS).reverse.dropWhile isWS).reverse

/-- A nonempty path pattern, checked before percent normalization. -/
def validPattern (syn : SyntaxPolicy) (bs : List UInt8) : Bool :=
  (decide (bs.head? = some 0x2f) || (syn.leadingWildcard && decide (bs.head? = some 0x2a))) &&
    validPathChars bs

/-- Attempt one physical line. The caller handles newline/BOM policy separately. -/
def parseLine (syn : SyntaxPolicy) (line : List UInt8) : Record :=
  let (body, comment) := line.span fun b => decide (b ≠ 0x23)
  if !validComment comment.tail then .malformed else
  let text := trimWS body
  if text.isEmpty then .blank else
  let (key, rest) := text.span fun b => decide (b ≠ 0x3a)
  match rest with
  | [] => .malformed
  | _ :: value =>
    let name := (trimWS key).map foldAscii
    let value := trimWS value
    if name = octets "user-agent" then
      if validIdentifier value || decide (value = [0x2a]) then .agent value else .malformed
    else if name = octets "allow" ∨ name = octets "disallow" then
      if value.isEmpty || validPattern syn value then
        .rule { allow := decide (name = octets "allow"), pattern := value }
      else .malformed
    else .other

/-- Physical line content and whether a CR, LF, or CRLF terminator was present. -/
structure PhysicalLine where
  /-- The line's octets, without its terminator. -/
  bytes : List UInt8
  /-- Whether a CR, LF or CRLF terminator ended the line. -/
  terminated : Bool
  deriving DecidableEq, Repr

private structure LineState where
  currentRev : List UInt8 := []
  linesRev : List PhysicalLine := []
  afterCR : Bool := false

private def lineStep (st : LineState) (b : UInt8) : LineState :=
  if b = 0x0d then
    { currentRev := [], linesRev := ⟨st.currentRev.reverse, true⟩ :: st.linesRev, afterCR := true }
  else if b = 0x0a then
    if st.afterCR then { st with afterCR := false }
    else { currentRev := [], linesRev := ⟨st.currentRev.reverse, true⟩ :: st.linesRev }
  else { st with currentRev := b :: st.currentRev, afterCR := false }

/-- Split CR, LF, and CRLF without interpreting other control octets as newlines. -/
def physicalLines (bs : List UInt8) : List PhysicalLine :=
  let st := bs.foldl lineStep {}
  st.linesRev.reverse ++
    if st.currentRev.isEmpty then [] else [⟨st.currentRev.reverse, false⟩]

private structure GroupState where
  agentsRev : List (List UInt8) := []
  rulesRev : List Rule := []
  groupsRev : List Group := []

private def currentGroup (st : GroupState) : Group :=
  ⟨st.agentsRev.reverse, st.rulesRev.reverse⟩

private def consumeRecord (st : GroupState) : Record → GroupState
  | .agent name =>
    if st.rulesRev.isEmpty then { st with agentsRev := name :: st.agentsRev }
    else { agentsRev := [name], groupsRev := currentGroup st :: st.groupsRev }
  | .rule value =>
    if st.agentsRev.isEmpty then st else { st with rulesRev := value :: st.rulesRev }
  | .blank | .other | .malformed => st

/-- Maximal grouping: empty rule records close the user-agent prefix; ignored records do not. -/
def parseRecords (records : List Record) : List Group :=
  let st := records.foldl consumeRecord {}
  if st.agentsRev.isEmpty then st.groupsRev.reverse
  else (currentGroup st :: st.groupsRev).reverse

/-- Parse every physical line, then combine only parseable user-agent and rule records. -/
def parseBytes (syn : SyntaxPolicy) (bs : List UInt8) : List Group :=
  let input := if syn.initialBOM && decide (bs.take 3 = [0xef, 0xbb, 0xbf]) then bs.drop 3 else bs
  let records := (physicalLines input).map fun line =>
    if line.terminated || syn.finalUnterminatedLine then parseLine syn line.bytes else .malformed
  parseRecords records

/-- String entry point; use `parseBytes` for potentially malformed UTF-8 input. -/
def parse (syn : SyntaxPolicy) (text : String) : List Group := parseBytes syn (octets text)

/-- A truncated last line is never mistaken for a complete rule. The minimum is 500 KiB. -/
def parseLimited (syn : SyntaxPolicy) (budget : { n : Nat // 512000 ≤ n })
    (bs : List UInt8) : List Group :=
  if bs.length ≤ budget.val then parseBytes syn bs
  else parseBytes { syn with finalUnterminatedLine := false } (bs.take budget.val)

/-- Section 2.2.4: inserting an extension record anywhere cannot change the groups. -/
theorem parseRecords_insert_other (before after : List Record) :
    parseRecords (before ++ .other :: after) = parseRecords (before ++ after) := by
  simp [parseRecords, List.foldl_append, consumeRecord]

/-- Transparent line-error recovery does not discard a later parseable record. -/
theorem parseRecords_insert_malformed (before after : List Record) :
    parseRecords (before ++ .malformed :: after) = parseRecords (before ++ after) := by
  simp [parseRecords, List.foldl_append, consumeRecord]

/-- Blank lines cannot split a group. -/
theorem parseRecords_insert_blank (before after : List Record) :
    parseRecords (before ++ .blank :: after) = parseRecords (before ++ after) := by
  simp [parseRecords, List.foldl_append, consumeRecord]

/-- An input within the byte budget is parsed without truncation. -/
theorem parseLimited_of_length_le (syn : SyntaxPolicy) (budget : { n : Nat // 512000 ≤ n })
    (bs : List UInt8) (h : bs.length ≤ budget.val) :
    parseLimited syn budget bs = parseBytes syn bs := by
  simp [parseLimited, h]

end Robots
