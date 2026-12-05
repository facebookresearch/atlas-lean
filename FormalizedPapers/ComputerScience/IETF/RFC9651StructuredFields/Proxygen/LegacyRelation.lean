/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.LegacyModel

/-!
# Relation: Proxygen priority parsing against RFC 9218

`httpPriorityFromString` parses with the pre-RFC Structured Headers parser and drops the whole
signal on any parse failure, out-of-range value or wrong type. RFC 9218 Section 4 requires a
Dictionary parse (RFC 9651) and then ignoring unknown parameters, out-of-range values and values
of unexpected types. The two agree on the forms clients send most (`u=N`, `u=N, i`, with
`N` in 0-7; `canonical_agree`) and disagree on others (the witnesses below, all
kernel-checked).

The HTTP/3 receiver turns a `none` into `HTTP_FRAME_ERROR`, a connection error, for frames whose
Priority Field Value RFC 9218 requires to be accepted (`hq_*`). The HTTP/2 receiver rejects a
PRIORITY_UPDATE whose Priority Field Value is empty with FRAME_SIZE_ERROR (`h2_empty_value`).
-/

namespace StructuredFields.Proxygen.Legacy

open StructuredFields.Spec (Priority priorityOfField h2PriorityUpdate h3PriorityUpdate H2Update
  H3Update)

/-- The RFC 9218 reading of a priority field value (RFC 8941 Dictionary), comparable with the
Proxygen result. -/
def rfc (s : Bytes) : Option Priority := priorityOfField .rfc8941 s

/-- Proxygen's `(urgency, incremental)` view, or `none` when it drops the signal. -/
def proxy (s : Bytes) : Option Priority :=
  (httpPriorityFromString s).map (fun p => ⟨p.urgency, p.incremental⟩)

/-- The canonical encodings `u=N` and `u=N, i` (`N` in 0-7) are read identically. -/
theorem canonical_agree :
    ∀ n, n < 8 →
      proxy (octets ("u=" ++ toString n)) = rfc (octets ("u=" ++ toString n)) ∧
      proxy (octets ("u=" ++ toString n ++ ", i")) = rfc (octets ("u=" ++ toString n ++ ", i")) := by
  decide +kernel

/-- A Boolean that is not the last member: RFC 9218 reads `u=2, i`; the older parser fails on
`?1` followed by more input (`parseBoolean` returns `VALUE_TOO_LONG`). -/
theorem boolean_not_last :
    rfc (octets "i=?1, u=2") = some ⟨2, true⟩ ∧ proxy (octets "i=?1, u=2") = none := by
  decide +kernel

/-- An explicit `i=?0` in the middle has the same effect. -/
theorem boolean_false_not_last :
    rfc (octets "i=?0, u=1") = some ⟨1, false⟩ ∧ proxy (octets "i=?0, u=1") = none := by
  decide +kernel

/-- An unknown parameter with a Token value must be ignored; the older parser has no Tokens. -/
theorem token_member :
    rfc (octets "u=1, x=abc") = some ⟨1, false⟩ ∧ proxy (octets "u=1, x=abc") = none := by
  decide +kernel

/-- An out-of-range urgency must be ignored, keeping `i`; Proxygen drops the whole signal. -/
theorem out_of_range :
    rfc (octets "u=9, i") = some ⟨3, true⟩ ∧ proxy (octets "u=9, i") = none := by
  decide +kernel

/-- A value of an unexpected type must be ignored, keeping the other parameter. -/
theorem wrong_type :
    rfc (octets "u=1.0, i") = some ⟨3, true⟩ ∧ proxy (octets "u=1.0, i") = none := by
  decide +kernel

/-- A repeated key: RFC 9651 keeps the last value; the older parser fails (`DUPLICATE_KEY`). -/
theorem duplicate_key :
    rfc (octets "u=1, u=2") = some ⟨2, false⟩ ∧ proxy (octets "u=1, u=2") = none := by
  decide +kernel

/-- Parameters on a member do not change its value; the older parser fails on `;`. -/
theorem member_parameters :
    rfc (octets "u=1;x") = some ⟨1, false⟩ ∧ proxy (octets "u=1;x") = none := by
  decide +kernel

/-- A key RFC 9651 allows (`.` and a leading `*`) that the older parser rejects. -/
theorem key_chars :
    rfc (octets "u=4, a.b=1") = some ⟨4, false⟩ ∧ proxy (octets "u=4, a.b=1") = none ∧
    rfc (octets "*x, u=4") = some ⟨4, false⟩ ∧ proxy (octets "*x, u=4") = none := by
  decide +kernel

/-- The other direction: whitespace after `=` is a parse failure in RFC 9651 (the field is
ignored, so defaults apply); the older parser skips it and applies `u=1`. -/
theorem ows_after_equals :
    rfc (octets "u= 1") = none ∧ proxy (octets "u= 1") = some ⟨1, false⟩ := by
  decide +kernel

/-- Integers longer than 15 digits fail RFC 9651 parsing; the older parser accepts 19. -/
theorem long_integer :
    rfc (octets "u=1, o=1234567890123456") = none ∧
    proxy (octets "u=1, o=1234567890123456") = some ⟨1, false⟩ := by
  decide +kernel

/-- Leading HTAB and the draft's `*base64*` binary content, both outside RFC 9651. Header values
reach `httpPriorityFromString` trimmed (`HTTPHeaders`), so the HTAB case applies to
PRIORITY_UPDATE frames only. -/
theorem htab_and_draft_binary :
    rfc (octets "\tu=1") = none ∧ proxy (octets "\tu=1") = some ⟨1, false⟩ ∧
    rfc (octets "u=1, x=*YQ==*") = none ∧ proxy (octets "u=1, x=*YQ==*") = some ⟨1, false⟩ := by
  decide +kernel

/-- An empty Priority Field Value is an empty Dictionary (all defaults); Proxygen returns
`none`. -/
theorem empty_value : rfc [] = some ⟨3, false⟩ ∧ proxy [] = none := by decide +kernel

/-! ## PRIORITY_UPDATE receivers -/

/-- HTTP/3: a PRIORITY_UPDATE for stream 4 with an empty Priority Field Value applies the
defaults under RFC 9218; Proxygen returns `HTTP_FRAME_ERROR` (a connection error). -/
theorem hq_empty_value :
    h3PriorityUpdate [4] = .apply 4 ⟨3, false⟩ ∧ hqParsePriorityUpdate [4] = .error .frameError := by
  decide +kernel

/-- HTTP/3: `i=?1, u=2` and `u=1, x=abc` are valid Priority Field Values; Proxygen closes the
connection. -/
theorem hq_valid_values_rejected :
    h3PriorityUpdate ([4] ++ octets "i=?1, u=2") = .apply 4 ⟨2, true⟩ ∧
    hqParsePriorityUpdate ([4] ++ octets "i=?1, u=2") = .error .frameError ∧
    h3PriorityUpdate ([4] ++ octets "u=1, x=abc") = .apply 4 ⟨1, false⟩ ∧
    hqParsePriorityUpdate ([4] ++ octets "u=1, x=abc") = .error .frameError ∧
    h3PriorityUpdate ([4] ++ octets "u=9") = .apply 4 ⟨3, false⟩ ∧
    hqParsePriorityUpdate ([4] ++ octets "u=9") = .error .frameError := by
  decide +kernel

/-- HTTP/3 error codes: a truncated element-ID varint is `HTTP_ID_ERROR` where RFC 9114 Section
7.1 requires H3_FRAME_ERROR, and an unparsable value is `HTTP_FRAME_ERROR` where RFC 9218 Section
7 permits only H3_GENERAL_PROTOCOL_ERROR. -/
theorem hq_error_codes :
    Spec.h3ErrorCode (h3PriorityUpdate [0x40]) = some .frameError ∧
    hqParsePriorityUpdate [0x40] = .error .idError ∧
    Spec.h3ErrorCode (h3PriorityUpdate ([4] ++ octets "u=1,")) = some .generalProtocolError ∧
    hqParsePriorityUpdate ([4] ++ octets "u=1,") = .error .frameError := by
  decide +kernel

/-- HTTP/2: a PRIORITY_UPDATE on stream 0 for stream 1 with an empty Priority Field Value (frame
length 4) applies the defaults under RFC 9218; Proxygen returns FRAME_SIZE_ERROR (a connection
error). -/
theorem h2_empty_value :
    h2PriorityUpdate 0 [0, 0, 0, 1] = .apply 1 ⟨3, false⟩ ∧
    h2ParsePriorityUpdate 0 [0, 0, 0, 1] = .connectionError .frameSizeError := by
  decide +kernel

/-- HTTP/2: the Prioritized Stream ID 0 MUST be a PROTOCOL_ERROR; Proxygen delivers
`onPriority(0, ...)`. -/
theorem h2_stream_zero :
    h2PriorityUpdate 0 ([0, 0, 0, 0] ++ octets "u=1") = .connectionError .protocolError ∧
    h2ParsePriorityUpdate 0 ([0, 0, 0, 0] ++ octets "u=1") = .onPriority 0 ⟨1, false, 0, false, 0⟩ := by
  decide +kernel

/-- HTTP/2: an unparsable value falls back to `HTTPPriority{}`, whose incremental flag is true
(Proxygen's default) rather than RFC 9218's false. -/
theorem h2_fallback_incremental :
    h2ParsePriorityUpdate 0 ([0, 0, 0, 1] ++ octets "u=1, x=abc") = .onPriority 1 HTTPPriority.default ∧
    HTTPPriority.default.incremental = true ∧ Spec.Priority.default.incremental = false := by
  decide +kernel

end StructuredFields.Proxygen.Legacy
