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
# RFC 7396 Appendix A, by the specification and by folly's `merge_patch`
-/

namespace Rfc8259JsonTest.MergePatchTests

open Rfc8259Json Spec
open scoped Rfc8259Json Rfc8259JsonTest

/-- The value of a JSON text (`null` if it is not one). -/
def J (s : List Char) : JValue := (parse s).getD .null

/-- Appendix A row: MergePatch of the original by the patch is the result, by
the specification and by folly. -/
def row (o p r : List Char) : Bool :=
  MergePatch.mergePatch (J o) (J p) == J r && Folly.mergePatch (J o) (J p) == J r

example : row (chars! "{\"a\":\"b\"}") (chars! "{\"a\":\"c\"}") (chars! "{\"a\":\"c\"}") = true := by decide +kernel
example : row (chars! "{\"a\":\"b\"}") (chars! "{\"b\":\"c\"}") (chars! "{\"a\":\"b\",\"b\":\"c\"}") = true := by
  decide +kernel
example : row (chars! "{\"a\":\"b\"}") (chars! "{\"a\":null}") (chars! "{}") = true := by decide +kernel
example : row (chars! "{\"a\":\"b\",\"b\":\"c\"}") (chars! "{\"a\":null}") (chars! "{\"b\":\"c\"}") = true := by
  decide +kernel
example : row (chars! "{\"a\":[\"b\"]}") (chars! "{\"a\":\"c\"}") (chars! "{\"a\":\"c\"}") = true := by decide +kernel
example : row (chars! "{\"a\":\"c\"}") (chars! "{\"a\":[\"b\"]}") (chars! "{\"a\":[\"b\"]}") = true := by decide +kernel
example : row (chars! "{\"a\": {\"b\": \"c\"}}") (chars! "{\"a\": {\"b\": \"d\", \"c\": null}}")
    (chars! "{\"a\": {\"b\": \"d\"}}") = true := by decide +kernel
example : row (chars! "{\"a\": [{\"b\":\"c\"}]}") (chars! "{\"a\": [1]}") (chars! "{\"a\": [1]}") = true := by
  decide +kernel
example : row (chars! "[\"a\",\"b\"]") (chars! "[\"c\",\"d\"]") (chars! "[\"c\",\"d\"]") = true := by decide +kernel
example : row (chars! "{\"a\":\"b\"}") (chars! "[\"c\"]") (chars! "[\"c\"]") = true := by decide +kernel
example : row (chars! "{\"a\":\"foo\"}") (chars! "null") (chars! "null") = true := by decide +kernel
example : row (chars! "{\"a\":\"foo\"}") (chars! "\"bar\"") (chars! "\"bar\"") = true := by decide +kernel
example : row (chars! "{\"e\":null}") (chars! "{\"a\":1}") (chars! "{\"e\":null,\"a\":1}") = true := by decide +kernel
example : row (chars! "[1,2]") (chars! "{\"a\":\"b\",\"c\":null}") (chars! "{\"a\":\"b\"}") = true := by decide +kernel
example : row (chars! "{}") (chars! "{\"a\":{\"bb\":{\"ccc\":null}}}") (chars! "{\"a\":{\"bb\":{}}}") = true := by
  decide +kernel

/-! §3 example. -/
example : row (chars! "{\"title\": \"Goodbye!\", \"author\" : {\"givenName\" : \"John\", \"familyName\" : \"Doe\"},
      \"tags\":[ \"example\", \"sample\" ], \"content\": \"This will be unchanged\"}")
    (chars! "{\"title\": \"Hello!\", \"phoneNumber\": \"+01-123-456-7890\", \"author\": {\"familyName\": null},
      \"tags\": [ \"example\" ]}")
    (chars! "{\"title\": \"Hello!\", \"author\" : {\"givenName\" : \"John\"}, \"tags\": [ \"example\" ],
      \"content\": \"This will be unchanged\", \"phoneNumber\": \"+01-123-456-7890\"}") = true := by
  decide +kernel

/-! §1 example. -/
example : row (chars! "{\"a\": \"b\", \"c\": {\"d\": \"e\", \"f\": \"g\"}}")
    (chars! "{\"a\":\"z\", \"c\": {\"f\": null}}") (chars! "{\"a\": \"z\", \"c\": {\"d\": \"e\"}}") = true := by
  decide +kernel

end Rfc8259JsonTest.MergePatchTests
