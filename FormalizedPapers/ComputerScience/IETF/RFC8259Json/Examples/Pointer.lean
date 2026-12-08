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
# RFC 6901 §5 examples, and the implementations' pointers
-/

namespace Rfc8259JsonTest.PointerTests

open Rfc8259Json Spec Spec.Pointer
open scoped Rfc8259Json Rfc8259JsonTest

/-- The §5 document. -/
def doc : JValue := (parse (chars! "{
      \"foo\": [\"bar\", \"baz\"],
      \"\": 0,
      \"a/b\": 1,
      \"c%d\": 2,
      \"e^f\": 3,
      \"g|h\": 4,
      \"i\\\\j\": 5,
      \"k\\\"l\": 6,
      \" \": 7,
      \"m~n\": 8
   }")).getD .null

/-- The number token of a digit. -/
def n (d : Char) : JValue := .num ⟨false, [d], [], none⟩

example : resolve doc [] = some doc := by decide +kernel
example : resolve doc (chars! "/foo") = some (.arr [.str (chars! "bar"), .str (chars! "baz")]) := by decide +kernel
example : resolve doc (chars! "/foo/0") = some (.str (chars! "bar")) := by decide +kernel
example : resolve doc (chars! "/") = some (n '0') := by decide +kernel
example : resolve doc (chars! "/a~1b") = some (n '1') := by decide +kernel
example : resolve doc (chars! "/c%d") = some (n '2') := by decide +kernel
example : resolve doc (chars! "/e^f") = some (n '3') := by decide +kernel
example : resolve doc (chars! "/g|h") = some (n '4') := by decide +kernel
example : resolve doc (chars! "/i\\j") = some (n '5') := by decide +kernel
example : resolve doc (chars! "/k\"l") = some (n '6') := by decide +kernel
example : resolve doc (chars! "/ ") = some (n '7') := by decide +kernel
example : resolve doc (chars! "/m~0n") = some (n '8') := by decide +kernel

/-- §5 end to end: each pointer as the RFC writes it, a JSON string, is read
as JSON and then evaluated. -/
def viaJson (js : List Char) : Option JValue :=
  match parse js with
  | some (.str p) => resolve doc p
  | _ => none

example : [(chars! "\"\"", doc),
    (chars! "\"/foo\"", .arr [.str (chars! "bar"), .str (chars! "baz")]),
    (chars! "\"/foo/0\"", .str (chars! "bar")), (chars! "\"/\"", n '0'), (chars! "\"/a~1b\"", n '1'),
    (chars! "\"/c%d\"", n '2'), (chars! "\"/e^f\"", n '3'), (chars! "\"/g|h\"", n '4'),
    (chars! "\"/i\\\\j\"", n '5'), (chars! "\"/k\\\"l\"", n '6'), (chars! "\"/ \"", n '7'),
    (chars! "\"/m~0n\"", n '8')].all (fun (js, v) => viaJson js == some v) = true := by decide +kernel

/-! §3–§4 boundaries. -/
example : parsePointer (chars! "foo") = none := by decide +kernel
example : parsePointer (chars! "/~2") = none := by decide +kernel
example : parsePointer (chars! "/a~") = none := by decide +kernel
/-- `~01` is `~1`, never `/`. -/
example : parsePointer (chars! "/~01") = some [['~', '1']] := by decide +kernel
example : resolve doc (chars! "/foo/01") = none := by decide +kernel
example : resolve doc (chars! "/foo/-") = none := by decide +kernel
example : resolve doc (chars! "/foo/2") = none := by decide +kernel
example : resolve doc (chars! "/foo/+1") = none := by decide +kernel
example : resolve doc (chars! "/foo/0/x") = none := by decide +kernel
/-- §4: evaluation fails on a repeated member name. -/
example : resolve (.obj [(['a'], n '1'), (['a'], n '2')]) (chars! "/a") = none := by decide +kernel
example : resolve (.obj [(['a'], n '1'), (['b'], n '2')]) (chars! "/b") = some (n '2') := by decide +kernel

/-! folly: `try_parse` and `try_get_ptr` agree with the specification on these
(`FollyRelation.tryParse_eq`, `getPtrLoop_eq` prove it for all inputs); a
bad index throws from `get_ptr`. -/
example : Folly.tryParse (chars! "/m~0n") = some [chars! "m~n"] := by decide +kernel
example : Folly.tryGetPtr doc [chars! "foo", ['1']] = .ok (.str (chars! "baz")) := by decide +kernel
example : Folly.getPtr doc [chars! "foo", ['0', '1']] = .error .indexHasLeadingZero := by decide +kernel
example : Folly.getPtr doc [chars! "foo", ['-']] = .ok none := by decide +kernel
example : Folly.getPtr doc [chars! "foo", ['-'], ['x']] = .ok none := by decide +kernel
example : Folly.getPtr doc [chars! "foo", chars! "x"] = .error .indexNotNumeric := by decide +kernel
example : Folly.getPtr doc [[], ['x']] = .error .elementNotObjectOrArray := by decide +kernel

end Rfc8259JsonTest.PointerTests
