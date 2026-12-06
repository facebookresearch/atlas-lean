/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Examples.Fixtures
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Parse
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Serialize

/-! The specification against the HTTPWG structured-field-tests (all hand-written fixture
files). -/

namespace StructuredFieldsTest

open StructuredFields StructuredFields.Spec
open scoped StructuredFields

/-- The specification's parsers. -/
def specParser : Parser := ⟨parseItemField {}, parseList {}, parseDict {}⟩
/-- The specification's serializers. -/
def specSerializer : Serializer := ⟨serItem .rfc9651, serList .rfc9651, serDict .rfc9651⟩

theorem httpwg_count : httpwg.length = 211 := by decide +kernel

/-- Every fixture passes: `must_fail` inputs fail, the others parse to the expected value
(`can_fail` ones may also fail; `spec_accepts_can_fail` shows that all four parse). -/
theorem spec_passes_httpwg : failures specParser httpwg = [] := by decide +kernel

/-- Every expected value serializes to its canonical form. -/
theorem spec_serializes_httpwg : serFailures specSerializer httpwg = [] := by decide +kernel

/-- The four `can_fail` fixtures (`httpwg_can_fail`) parse: the two Base64 ones (missing padding,
non-zero pad bits), which the recommended base64 decoder accepts, and the String and Display String
whose two field lines combine with `, ` into one value. -/
theorem spec_accepts_can_fail :
    (httpwg.filter (·.canFail)).all (fun f => (specParser.run f).isSome) = true := by decide +kernel

/-- The `can_fail` fixtures are these four. -/
theorem httpwg_can_fail :
    (httpwg.filter (·.canFail)).map (·.name) =
      ["binary.json: bad padding", "binary.json: non-zero pad bits",
        "display-string.json: two lines display string", "string.json: two lines string"] := by
  decide +kernel

end StructuredFieldsTest
