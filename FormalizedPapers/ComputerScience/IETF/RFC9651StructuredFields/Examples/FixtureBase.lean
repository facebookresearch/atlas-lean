/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Value

/-! Shared shape of HTTPWG structured-field-tests fixtures and the conformance check. -/

namespace StructuredFieldsTest

open StructuredFields
open scoped StructuredFields

/-- A parsed field value of one of the three field types. -/
inductive Parsed where
  | item (i : Item)
  | list (l : SFList)
  | dict (d : Dict)
  deriving DecidableEq, Repr

/-- One fixture: `kind` 0 = item, 1 = list, 2 = dictionary; `raw` is the combined field value. -/
structure Fixture where
  /-- The fixture's name, with its file. -/
  name : String
  /-- The field type: 0 item, 1 list, 2 dictionary. -/
  kind : Nat
  /-- The combined field value. -/
  raw : Bytes
  /-- The fixture's `must_fail` flag. -/
  mustFail : Bool
  /-- The fixture's `can_fail` flag. -/
  canFail : Bool
  /-- The expected value, if any. -/
  expected : Option Parsed
  /-- The serialization of `expected` (`canonical`, or `raw` when absent). -/
  canonical : Option Bytes
  /-- From `date.json` or `display-string.json` (types RFC 8941 lacks). -/
  rfc9651Only : Bool

/-- A parser for the three field types. -/
structure Parser where
  /-- The Item parser. -/
  item : Bytes → Option Item
  /-- The List parser. -/
  list : Bytes → Option SFList
  /-- The Dictionary parser. -/
  dict : Bytes → Option Dict

/-- The parser for the fixture's field type, run on its value. -/
def Parser.run (p : Parser) (f : Fixture) : Option Parsed :=
  match f.kind with
  | 0 => (p.item f.raw).map .item
  | 1 => (p.list f.raw).map .list
  | _ => (p.dict f.raw).map .dict

/-- The fixture's pass rule: `must_fail` cases fail; `can_fail` cases fail or produce the
expected value; all other cases produce the expected value. -/
def Fixture.passes (f : Fixture) (out : Option Parsed) : Bool :=
  if f.mustFail then out.isNone
  else if f.canFail then out.isNone || out == f.expected
  else out == f.expected

/-- The names of the fixtures the parser does not pass. -/
def failures (p : Parser) (fs : List Fixture) : List String :=
  (fs.filter (fun f => !f.passes (p.run f))).map (·.name)

/-- A serializer for the three field types. -/
structure Serializer where
  /-- The Item serializer. -/
  item : Item → Option Bytes
  /-- The List serializer. -/
  list : SFList → Option Bytes
  /-- The Dictionary serializer. -/
  dict : Dict → Option Bytes

/-- The serializer for a parsed value's field type. -/
def Serializer.run (s : Serializer) : Parsed → Option Bytes
  | .item i => s.item i
  | .list l => s.list l
  | .dict d => s.dict d

/-- Fixtures whose expected value does not serialize to the canonical form. -/
def serFailures (s : Serializer) (fs : List Fixture) : List String :=
  (fs.filter (fun f =>
    match f.expected, f.canonical with
    | some e, some c => s.run e != some c
    | _, _ => false)).map (·.name)

end StructuredFieldsTest
