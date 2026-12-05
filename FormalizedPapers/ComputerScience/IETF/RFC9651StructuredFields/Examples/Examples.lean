/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Value
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Base64
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Utf8
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Parse
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Serialize
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Priority
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Lemmas
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.Rfc9651Model
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.Rfc9651Relation
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.Utf8Relation
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.Rfc9651Encoder
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.Rfc9651EncoderRelation
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.LegacyModel
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.LegacyRelation

/-! Kernel-checked examples from RFC 9651 Section 3 and RFC 9218 Sections 4.1-4.2. -/

namespace StructuredFieldsTest

open StructuredFields StructuredFields.Spec
open scoped StructuredFields

private def tok (s : String) : BareItem := .token (octets s)
private def str (s : String) : BareItem := .string (octets s)
private def it (b : BareItem) : Item := ⟨b, []⟩

/-- Section 3.1: `sugar, tea, rum`, also sent as the two field lines `sugar, tea` and `rum`. -/
theorem list_example :
    parseList {} (octets "sugar, tea, rum") =
      some [.item (it (tok "sugar")), .item (it (tok "tea")), .item (it (tok "rum"))] ∧
    parseListLines {} [octets "sugar, tea", octets "rum"] =
      some [.item (it (tok "sugar")), .item (it (tok "tea")), .item (it (tok "rum"))] := by
  decide +kernel

/-- Section 4.2: combined field lines. A Dictionary member split across lines does not survive
(the combined value fails), a String split across lines gains the separator, and an Item field
sent twice fails. -/
theorem field_lines_example :
    combineFieldLines [octets "a=1", octets "b, c=3"] = octets "a=1, b, c=3" ∧
    parseDictLines {} [octets "a=1", octets "b, c=3"] =
      some [(octets "a", .item (it (.integer 1))), (octets "b", .item (it (.boolean true))),
        (octets "c", .item (it (.integer 3)))] ∧
    parseDictLines {} [octets "a=", octets "1"] = none ∧
    parseListLines {} [octets "\"x", octets "y\""] = some [.item (it (str "x, y"))] ∧
    parseItemLines {} [octets "1", octets "2"] = none ∧
    parseListLines {} [] = some [] := by
  decide +kernel

/-- Section 3.1.1: inner lists, including the empty one. -/
theorem inner_list_example :
    parseList {} (octets "(\"foo\" \"bar\"), (\"baz\"), (\"bat\" \"one\"), ()") =
      some [.inner [it (str "foo"), it (str "bar")] [], .inner [it (str "baz")] [],
        .inner [it (str "bat"), it (str "one")] [], .inner [] []] := by
  decide +kernel

/-- Section 3.1.1: parameters on items and on inner lists. -/
theorem inner_list_params_example :
    parseList {} (octets "(\"foo\"; a=1;b=2);lvl=5, (\"bar\" \"baz\");lvl=1") =
      some [.inner [⟨str "foo", [(octets "a", .integer 1), (octets "b", .integer 2)]⟩]
          [(octets "lvl", .integer 5)],
        .inner [it (str "bar"), it (str "baz")] [(octets "lvl", .integer 1)]] := by
  decide +kernel

/-- Section 3.1.2: a parameter without a value is Boolean true. -/
theorem params_example :
    parseItemField {} (octets "1; a; b=?0") =
      some ⟨.integer 1, [(octets "a", .boolean true), (octets "b", .boolean false)]⟩ := by
  decide +kernel

/-- Section 3.2: dictionary members, Boolean-true members with parameters. -/
theorem dict_example :
    parseDict {} (octets "a=?0, b, c; foo=bar") =
      some [(octets "a", .item (it (.boolean false))), (octets "b", .item (it (.boolean true))),
        (octets "c", .item ⟨.boolean true, [(octets "foo", tok "bar")]⟩)] ∧
    parseDict {} (octets "en=\"Applepie\", da=:w4ZibGV0w6ZydGU=:") =
      some [(octets "en", .item (it (str "Applepie"))),
        (octets "da", .item (it (.byteSeq (octets "Æblet" ++ octets "ærte"))))] := by
  decide +kernel

/-- Section 3.2: a dictionary split over two field lines combines into one. -/
theorem dict_split_example :
    parseDictLines {} [octets "foo=1", octets "bar=2"] =
      some [(octets "foo", .item (it (.integer 1))), (octets "bar", .item (it (.integer 2)))] := by
  decide +kernel

/-- Sections 3.3.1-3.3.8: one example of each item type. -/
theorem item_examples :
    parseItemField {} (octets "5; foo=bar") = some ⟨.integer 5, [(octets "foo", tok "bar")]⟩ ∧
    parseItemField {} (octets "4.5") = some (it (.decimal 4500)) ∧
    parseItemField {} (octets "\"hello world\"") = some (it (str "hello world")) ∧
    parseItemField {} (octets "foo123/456") = some (it (tok "foo123/456")) ∧
    parseItemField {} (octets ":cHJldGVuZCB0aGlzIGlzIGJpbmFyeSBjb250ZW50Lg==:") =
      some (it (.byteSeq (octets "pretend this is binary content."))) ∧
    parseItemField {} (octets "?1") = some (it (.boolean true)) ∧
    parseItemField {} (octets "@1659578233") = some (it (.date 1659578233)) ∧
    parseItemField {} (octets "%\"This is intended for display to %c3%bcsers.\"") =
      some (it (.displayString (octets "This is intended for display to üsers."))) := by
  decide +kernel

/-- RFC 8941 has no Dates or Display Strings. -/
theorem rfc8941_profile :
    parseItemField { profile := .rfc8941 } (octets "@1659578233") = none ∧
    parseItemField { profile := .rfc8941 } (octets "%\"x\"") = none ∧
    parseItemField { profile := .rfc8941 } (octets "4.5") = some (it (.decimal 4500)) := by
  decide +kernel

/-- Boundaries of Section 4.2.4: 15 integer digits, 12 integer and 3 fraction digits. -/
theorem number_boundaries :
    parseItemField {} (octets "-999999999999999") = some (it (.integer (-999999999999999))) ∧
    parseItemField {} (octets "1000000000000000") = none ∧
    parseItemField {} (octets "999999999999.999") = some (it (.decimal 999999999999999)) ∧
    parseItemField {} (octets "1000000000000.0") = none ∧
    parseItemField {} (octets "1.1234") = none ∧
    parseItemField {} (octets "1.") = none ∧
    parseItemField {} (octets "-0") = some (it (.integer 0)) := by
  decide +kernel

/-- Section 4.1: serialization examples, including a Decimal with trailing zeros trimmed and a
Boolean-true dictionary member written as its key. -/
theorem serialize_examples :
    serItem .rfc9651 (it (.decimal 4500)) = some (octets "4.5") ∧
    serItem .rfc9651 (it (.decimal 0)) = some (octets "0.0") ∧
    serItem .rfc9651 (it (.decimal (-50))) = some (octets "-0.05") ∧
    serDict .rfc9651 [(octets "a", .item (it (.boolean true))), (octets "b", .item (it (.integer 2)))] =
      some (octets "a, b=2") ∧
    serItem .rfc9651 (it (.string (octets "a\"b"))) = some (octets "\"a\\\"b\"") ∧
    serItem .rfc9651 (it (.integer 1000000000000000)) = none := by
  decide +kernel

/-- Sections 3.1.2 and 3.2: keys are unique, so a list with a repeated key is not an RFC 9651
value. On one, the serializers write every entry, and parsing that text keeps one entry per key
with the last value (Sections 4.2.2 step 2.4, 4.2.3.2 step 2.7): the round trip fails, which is
why the theorems relating an encoder to Section 4.1 assume `Dict.UniqueKeys`, `SFList.UniqueKeys`
or `Item.UniqueKeys`. -/
theorem repeated_key_example :
    ¬ Dict.UniqueKeys
      [(octets "a", .item (it (.integer 1))), (octets "a", .item (it (.integer 2)))] ∧
    serDict .rfc9651 [(octets "a", .item (it (.integer 1))), (octets "a", .item (it (.integer 2)))] =
      some (octets "a=1, a=2") ∧
    parseDict {} (octets "a=1, a=2") = some [(octets "a", .item (it (.integer 2)))] ∧
    ¬ Item.UniqueKeys ⟨.integer 1, [(octets "a", .integer 1), (octets "a", .integer 2)]⟩ ∧
    serItem .rfc9651 ⟨.integer 1, [(octets "a", .integer 1), (octets "a", .integer 2)]⟩ =
      some (octets "1;a=1;a=2") ∧
    parseItemField {} (octets "1;a=1;a=2") = some ⟨.integer 1, [(octets "a", .integer 2)]⟩ := by
  decide +kernel

/-- Long inputs: a 400-octet Token, a 200-octet Dictionary key and a 400-character Byte Sequence
parse (`spanP` computes its recursive split once per octet). -/
theorem long_input_example :
    parseItemField {} (List.replicate 400 0x61) = some (it (.token (List.replicate 400 0x61))) ∧
    parseDict {} (List.replicate 200 0x61 ++ octets "=1") =
      some [(List.replicate 200 0x61, .item (it (.integer 1)))] ∧
    parseItemField {} ([0x3a] ++ List.replicate 400 0x41 ++ [0x3a]) =
      some (it (.byteSeq (List.replicate 300 0))) := by
  decide +kernel

/-- Section 4.1 step 1: an empty List or Dictionary omits the field. -/
theorem serialize_field_examples :
    serializeListField .rfc9651 [] = some .omit ∧
    serializeDictField .rfc9651 [] = some .omit ∧
    serializeListField .rfc9651 [.item (it (.integer 1))] = some (.value (octets "1")) ∧
    serializeItemField .rfc9651 (it (.boolean false)) = some (.value (octets "?0")) := by
  decide +kernel

/-- RFC 9218 Section 4.1 (`u=0`), Section 4.2 (`u=5, i`), defaults, and ignored parameters, with
the RFC 8941 Dictionary that RFC 9218 cites. -/
theorem priority_examples :
    priorityOfField .rfc8941 (octets "u=0") = some ⟨0, false⟩ ∧
    priorityOfField .rfc8941 (octets "u=5, i") = some ⟨5, true⟩ ∧
    priorityOfField .rfc8941 [] = some Priority.default ∧
    priorityOfField .rfc8941 (octets "u=8, i=?1, x") = some ⟨3, true⟩ ∧
    priorityOfField .rfc8941 (octets "u=1, i=1") = some ⟨1, false⟩ ∧
    priorityOfField .rfc8941 (octets "u=1,") = none := by
  decide +kernel

/-- RFC 9651 Section 2.4: a Date in an ignored parameter makes the RFC 8941 parse fail (the field is
ignored), while a parser upgraded to RFC 9651 accepts the field and applies `u=1`. -/
theorem priority_profile_upgrade :
    priorityOfField .rfc8941 (octets "u=1, x=@0") = none ∧
    priorityOfField .rfc9651 (octets "u=1, x=@0") = some ⟨1, false⟩ := by
  decide +kernel

/-- RFC 9218 Section 7.1: frame-level checks before the Priority Field Value. -/
theorem h2_update_examples :
    h2PriorityUpdate 1 [0, 0, 0, 1] = .connectionError .protocolError ∧
    h2PriorityUpdate 0 [0, 0, 1] = .connectionError .frameSizeError ∧
    h2PriorityUpdate 0 ([0x80, 0, 0, 3] ++ octets "u=2") = .apply 3 ⟨2, false⟩ ∧
    h2PriorityUpdate 0 ([0, 0, 0, 3] ++ octets "u=2,") = .unparsable 3 := by
  decide +kernel

end StructuredFieldsTest
