/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `folly/json/json_pointer.cpp`, `folly/json/dynamic.cpp`, `folly/json/dynamic-inl.h` and `folly/json/json.cpp` from folly (https://github.com/meta/folly), commit `e835c86aa0b44b3082e53464c5a55c119f7eabce`, distributed under the Apache License, Version 2.0 by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Pointer
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.MergePatch
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Serialize

/-!
# Model: folly `json_pointer`, `dynamic::try_get_ptr`, `dynamic::merge_patch`,
`json::escapeString`

Transcribed from `folly/json/json_pointer.cpp`, `folly/json/dynamic.cpp`,
`folly/json/dynamic-inl.h` and `folly/json/json.cpp` (at the folly commit named in the credit block above). A `dynamic` object is an F14 map with unique keys; a
member list in insertion order stands for it, and the theorems about these
models assume unique names where the map would guarantee them.
-/

namespace Rfc8259Json.Folly

open Spec (isDigit)

/-! ## `json_pointer::try_parse` -/

/-- `json_pointer::unescape`, left to right: `~1` is `/`, `~0` is `~`, any
other `~` (or a final one) fails. -/
def unescape : List Char → Option (List Char)
  | [] => some []
  | c :: r =>
    if c ≠ '~' then (unescape r).map (c :: ·)
    else
      match r with
      | [] => none
      | d :: r' =>
        if d = '1' then (unescape r').map ('/' :: ·)
        else if d = '0' then (unescape r').map ('~' :: ·)
        else none

/-- `folly::splitTo('/', str)`: the pieces between every `/`, empty ones kept. -/
def splitTo : List Char → List (List Char)
  | [] => [[]]
  | c :: r =>
    match splitTo r with
    | t :: ts => if c = '/' then [] :: t :: ts else (c :: t) :: ts
    | [] => [[c]]

/-- `json_pointer::try_parse`: `none` for `invalid_first_character` or
`invalid_escape_sequence`. -/
def tryParse (s : List Char) : Option (List (List Char)) :=
  if s.isEmpty then some []
  else if s.head? ≠ some '/' then none
  else (splitTo s).tail.mapM unescape

/-! ## `dynamic::try_get_ptr` -/

/-- `json_pointer_resolution_error_code`. -/
inductive PtrErr where
  | keyNotFound
  | indexOutOfBounds
  | appendRequested
  | indexNotNumeric
  | indexHasLeadingZero
  | elementNotObjectOrArray
  | jsonPointerOutOfBounds
  deriving DecidableEq, Repr

/-- The loop of `try_get_ptr` over the tokens; `curr` is `none` after a `-`
that is not the last token. -/
def getPtrLoop {N : Type} : Option (Value N) → List (List Char) → Except PtrErr (Value N)
  | some v, [] => .ok v
  | none, [] => .error .jsonPointerOutOfBounds
  | none, _ :: _ => .error .jsonPointerOutOfBounds
  | some (.arr xs), t :: ts =>
    if t.length > 1 ∧ t.head? = some '0' then .error .indexHasLeadingZero
    else if t = ['-'] then (if ts.isEmpty then .error .appendRequested else getPtrLoop none ts)
    else if t.isEmpty || !(t.all isDigit) then .error .indexNotNumeric
    else if 2 ^ 64 ≤ Rfc8259Json.digitsValue t then .error .indexNotNumeric
    else
      match xs[Rfc8259Json.digitsValue t]? with
      | some v => getPtrLoop (some v) ts
      | none => .error .indexOutOfBounds
  | some (.obj ms), t :: ts =>
    match Spec.Pointer.lookup t ms with
    | some v => getPtrLoop (some v) ts
    | none => .error .keyNotFound
  | some _, _ :: _ => .error .elementNotObjectOrArray

/-- `dynamic::try_get_ptr`. -/
def tryGetPtr {N : Type} (v : Value N) (ts : List (List Char)) : Except PtrErr (Value N) :=
  if ts.isEmpty then .ok v else getPtrLoop (some v) ts

/-- `dynamic::get_ptr(json_pointer)`: the value, a null pointer (`none`), or a
thrown exception (`std::invalid_argument` for a bad index, `TypeError` for a
scalar). -/
def getPtr {N : Type} (v : Value N) (ts : List (List Char)) : Except PtrErr (Option (Value N)) :=
  match tryGetPtr v ts with
  | .ok x => .ok (some x)
  | .error .indexNotNumeric => .error .indexNotNumeric
  | .error .indexHasLeadingZero => .error .indexHasLeadingZero
  | .error .elementNotObjectOrArray => .error .elementNotObjectOrArray
  | .error _ => .ok none

/-! ## `dynamic::merge_patch` -/

/-- `self.find(name)` then `self.erase(it)`. -/
def eraseKey {N : Type} (k : List Char) : List (List Char × Value N) → List (List Char × Value N)
  | [] => []
  | (k', v) :: ms => if k' = k then ms else (k', v) :: eraseKey k ms

/-- Assigns to the stored value of `k` (a reference from `operator[]`). -/
def assign {N : Type} (k : List Char) (v : Value N) : List (List Char × Value N) → List (List Char × Value N)
  | [] => []
  | (k', v') :: ms => if k' = k then (k', v) :: ms else (k', v') :: assign k v ms

mutual
/-- `dynamic::merge_patch(patch)` applied to `self`. -/
def mergePatch {N : Type} (self : Value N) : Value N → Value N
  | .obj ps => .obj (mergeLoop (match self with | .obj ms => ms | _ => []) ps)
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .arr xs => .arr xs
/-- The loop over the patch's items: a null erases; anything else is merged
into `self[name]`, which `operator[]` first inserts as null when absent. -/
def mergeLoop {N : Type} (ms : List (List Char × Value N)) : List (List Char × Value N) → List (List Char × Value N)
  | [] => ms
  | (k, v) :: ps =>
    match v with
    | .null => mergeLoop (eraseKey k ms) ps
    | _ =>
      let ms₁ := if (Spec.Pointer.lookup k ms).isSome then ms else ms ++ [(k, .null)]
      mergeLoop (assign k (mergePatch ((Spec.Pointer.lookup k ms₁).getD .null) v) ms₁) ps
end

/-! ## `json::escapeString` with default options -/

/-- One character as `escapeStringImpl` writes it with default options: `"`
and `\` escaped, the short escapes for BS, FF, LF, CR, TAB, `\u00xx` for the
other controls, anything else copied (a multibyte UTF-8 character included). -/
def escapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c.toNat < 0x20 then
    if c = '\x08' then ['\\', 'b'] else if c = '\x0C' then ['\\', 'f']
    else if c = '\n' then ['\\', 'n'] else if c = '\r' then ['\\', 'r']
    else if c = '\t' then ['\\', 't']
    else ['\\', 'u', '0', '0', Spec.hexDigit (c.toNat / 16), Spec.hexDigit (c.toNat % 16)]
  else [c]

/-- `json::escapeString(input, out, opts)` with default `opts`. -/
def escapeString (s : List Char) : List Char := '"' :: (s.flatMap escapeChar ++ ['"'])

end Rfc8259Json.Folly
