/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# RFC 3676 format=flowed

The receiving side: §4.1 (Interpreting Format=Flowed) with the reception rules of §4.3 (the
Usenet signature separator), §4.4 (space-stuffing) and §4.5 (quote depth, and the
quote-depth-wins rule for a flowed line followed by a different quote depth). DelSp is applied
as §4.1 states it: when DelSp is "yes", the trailing space of a flowed line is deleted. `unflow`
renders each block as one line that, read back without DelSp, has the block's quote depth and
content (`analyze_render`).

The body is a list of lines. RFC 3676 lines end with CRLF; this development takes the lines with
their line ends removed, a boundary recorded in COVERAGE.md.
-/

namespace Rfc3676.Flowed


/-- The DASH DASH SP line of §4.3. -/
def sigSepContent : List UInt8 := [0x2d, 0x2d, 0x20]

/-- One line after §4.1's logical steps: quote marks counted and removed, one
space-stuffing space removed, and the line classified. -/
structure Line where
  /-- The number of leading quote marks (§4.5). -/
  depth : Nat
  /-- The content after quote and stuffing removal, with the DelSp space removed
  when DelSp is in force. -/
  content : List UInt8
  /-- Whether the line ends with a space and is not a signature separator (§4.1). -/
  flowed : Bool
  /-- Whether the line is the signature separator of §4.3. -/
  sigSep : Bool
deriving DecidableEq, Repr

/-- Count and strip the leading quote marks of §4.5. -/
def stripQuotes : List UInt8 → Nat × List UInt8
  | 0x3e :: rest => let (n, r) := stripQuotes rest; (n + 1, r)
  | l => (0, l)

/-- Remove one space-stuffing space (§4.4). -/
def unstuff : List UInt8 → List UInt8
  | 0x20 :: rest => rest
  | l => l

/-- §4.1: quote marks first, then stuffing, then the flowed test; a signature
separator (§4.3) is neither flowed nor fixed, and when DelSp is "yes" the trailing space of a
flowed line is deleted. §4.1 deletes it as part of interpreting every flowed line, so it is also
gone from a flowed line that quote-depth-wins (§4.5) leaves at the end of a paragraph. §4.3 tests
for a separator before the quote test and, on a quoted line, after quote and stuffing removal;
a stuffed unquoted `" -- "` is therefore a flowed line with content `-- `. -/
def analyze (delsp : Bool) (raw : List UInt8) : Line :=
  let (depth, afterQuotes) := stripQuotes raw
  let content := unstuff afterQuotes
  let isSig := decide (raw = sigSepContent) || (depth != 0 && decide (content = sigSepContent))
  let isFlowed := decide (content.getLast? = some 0x20) && !isSig
  let content := if isFlowed && delsp then content.dropLast else content
  { depth := depth, content := content, flowed := isFlowed, sigSep := isSig }

/-- A paragraph or a stand-alone line of the unflowed body: the quote depth it was
written at and the joined content. -/
structure Block where
  /-- The quote depth every line of the block shared. -/
  depth : Nat
  /-- The concatenated content of the block's lines. -/
  content : List UInt8
deriving DecidableEq, Repr

/-- Group analyzed lines into blocks, left to right. A paragraph is a run of
flowed lines at one quote depth closed by the next line (§4.1). §4.1's exceptions end the
paragraph before the line that breaks it: a different quote depth (§4.5's quote-depth-wins
rule) or a signature separator (§4.3); the end of the body ends it too. -/
def groupFrom (cur : Block) (prev : Line) : List Line → List Block
  | [] => [cur]
  | l :: ls =>
    if prev.flowed && l.depth == prev.depth && !l.sigSep then
      groupFrom { cur with content := cur.content ++ l.content } l ls
    else cur :: groupFrom { depth := l.depth, content := l.content } l ls

/-- The blocks of an analyzed body. -/
def blocksOf : List Line → List Block
  | [] => []
  | l :: ls => groupFrom { depth := l.depth, content := l.content } l ls

/-- Space-stuff a content that `analyze` would otherwise misread (§4.4): a leading space would be
deleted as stuffing and a leading `>` counted as a quote mark. Other contents are unchanged. -/
def stuff : List UInt8 → List UInt8
  | 0x20 :: rest => 0x20 :: 0x20 :: rest
  | 0x3e :: rest => 0x20 :: 0x3e :: rest
  | l => l

/-- Render a block as one line of the unflowed body: the quote marks it was written with (§4.5
re-quotes a reformatted line with its original depth), then its content, space-stuffed when it
starts with a space or `>`. By `analyze_render` the line, read back without DelSp, has the
block's depth and content, so a stuffed `>` at depth 0 and a quoted line stay apart. -/
def render (b : Block) : List UInt8 := List.replicate b.depth 0x3e ++ stuff b.content

theorem stripQuotes_replicate_append (n : Nat) (l : List UInt8) :
    stripQuotes (List.replicate n 0x3e ++ l) = ((stripQuotes l).1 + n, (stripQuotes l).2) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, stripQuotes, ih, Nat.add_assoc]

theorem stripQuotes_stuff (l : List UInt8) : stripQuotes (stuff l) = (0, stuff l) := by
  unfold stuff
  split
  · rfl
  · rfl
  · rename_i _ h62
    exact stripQuotes.eq_2 _ h62

theorem unstuff_stuff (l : List UInt8) : unstuff (stuff l) = l := by
  unfold stuff
  split
  · rfl
  · rfl
  · rename_i h32 _
    exact unstuff.eq_2 _ h32

/-- `render` loses nothing: read back without DelSp, a rendered block has the block's quote
depth and content. -/
theorem analyze_render (b : Block) :
    (analyze false (render b)).depth = b.depth ∧ (analyze false (render b)).content = b.content := by
  simp [analyze, render, stripQuotes_replicate_append, stripQuotes_stuff, unstuff_stuff]

/-- Different blocks render to different lines. -/
theorem render_injective {b c : Block} (h : render b = render c) : b = c := by
  have hb := analyze_render b
  have hc := analyze_render c
  rw [h, hc.1, hc.2] at hb
  cases b
  cases c
  simp_all

/-- The unflowed body (§4.1): analyze each line, group paragraphs, and
render one line per block. -/
def unflow (delsp : Bool) (lines : List (List UInt8)) : List (List UInt8) :=
  (blocksOf (lines.map (analyze delsp))).map render

end Rfc3676.Flowed
