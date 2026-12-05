/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Value
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Lexical
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Parse
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Serialize
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Pointer
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.MergePatch
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Facts
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Folly.Parse
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Folly.Dynamic
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Folly.Relation
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Folly.ParseRelation
import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Examples.Support

/-!
# RFC 8259 examples and boundaries
-/

namespace Rfc8259JsonTest.SpecTests

open Rfc8259Json Spec
open scoped Rfc8259Json Rfc8259JsonTest

/-- §13, first example (an image description). -/
def example1 : List Char := chars! "{
  \"Image\": {
    \"Width\":  800,
    \"Height\": 600,
    \"Title\":  \"View from 15th Floor\",
    \"Thumbnail\": {
      \"Url\":    \"http://www.example.com/image/481989943\",
      \"Height\": 125,
      \"Width\":  100
    },
    \"Animated\" : false,
    \"IDs\": [116, 943, 234, 38793]
  }
}"

/-- §13, second example (two locations). -/
def example2 : List Char := chars! "[
  {
    \"precision\": \"zip\",
    \"Latitude\":  37.7668,
    \"Longitude\": -122.3959,
    \"Address\":   \"\",
    \"City\":      \"SAN FRANCISCO\",
    \"State\":     \"CA\",
    \"Zip\":       \"94107\",
    \"Country\":   \"US\"
  },
  {
    \"precision\": \"zip\",
    \"Latitude\":  37.371991,
    \"Longitude\": -122.026020,
    \"Address\":   \"\",
    \"City\":      \"SUNNYVALE\",
    \"State\":     \"CA\",
    \"Zip\":       \"94085\",
    \"Country\":   \"US\"
  }
]"

example : accepts example1 = true := by decide +kernel
example : accepts example2 = true := by decide +kernel
/-- §13: a JSON text may be a bare scalar. -/
example : parse (chars! "\"Hello world!\"") = some (.str (chars! "Hello world!")) := by decide +kernel
example : parse (chars! "42") = some (.num ⟨false, ['4', '2'], [], none⟩) := by decide +kernel
example : parse (chars! "null") = some .null := by decide +kernel
example : parse (chars! "true") = some (.bool true) := by decide +kernel

/-! §2 whitespace: only space, tab, LF, CR. -/
example : accepts (chars! " \t\n\r[ 1 , 2 ]\r\n\t ") = true := by decide +kernel
example : accepts (chars! "\x0C1") = false := by decide +kernel
example : accepts (chars! "\x0B1") = false := by decide +kernel
example : accepts (chars! "\uFEFF{}") = false := by decide +kernel
example : accepts (chars! "") = false := by decide +kernel
example : accepts (chars! "1 2") = false := by decide +kernel

/-! §3 literals are lowercase and exact. -/
example : accepts (chars! "True") = false := by decide +kernel
example : accepts (chars! "nul") = false := by decide +kernel
example : accepts (chars! "nulls") = false := by decide +kernel
example : accepts (chars! "NaN") = false := by decide +kernel
example : accepts (chars! "Infinity") = false := by decide +kernel

/-! §4, §5 structure. -/
example : accepts (chars! "[1,]") = false := by decide +kernel
example : accepts (chars! "[,1]") = false := by decide +kernel
example : accepts (chars! "{\"a\":1,}") = false := by decide +kernel
example : accepts (chars! "{\"a\" 1}") = false := by decide +kernel
example : accepts (chars! "{1:1}") = false := by decide +kernel
/-- §4: repeated names are grammatical; the reader keeps both members. -/
example : parse (chars! "{\"a\":1,\"a\":2}") =
    some (.obj [(['a'], .num ⟨false, ['1'], [], none⟩), (['a'], .num ⟨false, ['2'], [], none⟩)]) := by decide +kernel

/-! §6 numbers. -/
example : accepts (chars! "-0") = true := by decide +kernel
example : accepts (chars! "0.5e-3") = true := by decide +kernel
example : accepts (chars! "1E+2") = true := by decide +kernel
example : accepts (chars! "01") = false := by decide +kernel
example : accepts (chars! "-01") = false := by decide +kernel
example : accepts (chars! "1.") = false := by decide +kernel
example : accepts (chars! ".5") = false := by decide +kernel
example : accepts (chars! "1e") = false := by decide +kernel
example : accepts (chars! "1e+") = false := by decide +kernel
example : accepts (chars! "+1") = false := by decide +kernel
example : accepts (chars! "-") = false := by decide +kernel
example : accepts (chars! "0x10") = false := by decide +kernel
/-- §6: 1E400 is grammatical; binary64 rounds it to infinity. -/
example : accepts (chars! "1E400") = true := by decide +kernel
example : (⟨false, ['1'], [], some ⟨true, none, ['4', '0', '0']⟩⟩ : Num).roundsFinite = false := by decide +kernel
example : (⟨false, ['1', '7', '9', '7', '6', '9', '3', '1', '3', '4', '8', '6', '2', '3', '1', '5', '7'],
    [], some ⟨false, none, ['2', '9', '2']⟩⟩ : Num).roundsFinite = true := by decide +kernel

/-! §7 strings. -/
example : parse (chars! "\"\\u005C\"") = some (.str ['\\']) := by decide +kernel
example : parse (chars! "\"\\\\\"") = some (.str ['\\']) := by decide +kernel
/-- §7: the G clef as a surrogate pair. -/
example : parse (chars! "\"\\uD834\\uDD1E\"") = some (.str [Char.ofNat 0x1D11E]) := by decide +kernel
example : parse (chars! "\"\\b\\f\\n\\r\\t\\/\\\"\"") = some (.str ['\x08', '\x0C', '\n', '\r', '\t', '/', '"']) := by
  decide +kernel
example : accepts (chars! "\"\x01\"") = false := by decide +kernel
example : accepts (chars! "\"\x00\"") = false := by decide +kernel
example : accepts (chars! "\"\\x41\"") = false := by decide +kernel
example : accepts (chars! "\"\\u00zz\"") = false := by decide +kernel
example : accepts (chars! "\"abc") = false := by decide +kernel
/-- §8.2: an unpaired surrogate escape is grammatical but denotes no Unicode
character; the reader refuses it. -/
example : stringSyntax (chars! "\\uDEAD\"") = some [] := by decide +kernel
example : stringBody (chars! "\\uDEAD\"") = none := by decide +kernel
example : stringBody (chars! "\\uD800\\u0041\"") = none := by decide +kernel

mutual
/-- A test printer for values whose numbers are `readerShaped` (not a
specified generator). -/
def ser : JValue → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .num n => serNum n
  | .str s => serString s
  | .arr xs => '[' :: (serElems xs ++ [']'])
  | .obj ms => '{' :: (serMembers ms ++ ['}'])
/-- Array elements separated by commas. -/
def serElems : List JValue → List Char
  | [] => []
  | [x] => ser x
  | x :: y :: xs => ser x ++ ',' :: serElems (y :: xs)
/-- Object members separated by commas. -/
def serMembers : List (List Char × JValue) → List Char
  | [] => []
  | [(k, v)] => serString k ++ ':' :: ser v
  | (k, v) :: m :: ms => serString k ++ ':' :: (ser v ++ ',' :: serMembers (m :: ms))
end

/-! Printed values read back, for reader-shaped numbers. -/
example : (⟨false, ['0'], ['5'], some ⟨true, some true, ['3']⟩⟩ : Num).readerShaped = true := by decide +kernel
example : (⟨false, [], [], none⟩ : Num).readerShaped = false ∧
    (⟨false, ['0', '1'], [], none⟩ : Num).readerShaped = false ∧
    (⟨false, ['x'], [], none⟩ : Num).readerShaped = false := by decide +kernel
example : parse (ser (.num ⟨true, ['1', '2'], ['5'], some ⟨true, some false, ['1', '0']⟩⟩)) =
    some (.num ⟨true, ['1', '2'], ['5'], some ⟨true, some false, ['1', '0']⟩⟩) := by decide +kernel
example : parse (ser (.obj [(['k'], .arr [.null, .bool true, .str ['"', '\x01']])])) =
    some (.obj [(['k'], .arr [.null, .bool true, .str ['"', '\x01']])]) := by decide +kernel
example : ser (.str ['"', '\\', '\x01']) = chars! "\"\\\"\\\\\\u0001\"" := by decide +kernel

end Rfc8259JsonTest.SpecTests
