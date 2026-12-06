/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9458ChunkedOhttp.Chunked

/-!
# Examples

Length encodings, streams and their parses, non-minimal lengths, truncated streams, and a long
stream.
-/

namespace ChunkedOhttp.Examples

open ChunkedOhttp

-- Minimal length encodings (RFC 9000 §16, Table 4), and the 2^14-byte chunks receivers must
-- accept (draft §3).
example : encodeLength 0 = [0] ∧ encodeLength 37 = [37] ∧ encodeLength 15293 = [0x7b, 0xbd] ∧
    encodeLength 16384 = [0x80, 0x00, 0x40, 0x00] := by decide

-- `Quic.Spec.readVarint` accepts non-minimal encodings and reads only what the first byte announces.
example : Quic.Spec.readVarint [0x40, 0x25, 9] = some (37, [9]) := by decide
example : Quic.Spec.readVarint [0x7b, 0xbd] = some (15293, []) := by decide
example : Quic.Spec.readVarint [0x80, 0x00, 0x40] = none := by decide

-- A stream: two non-final chunks, a zero length, the final chunk.
example : encodeStream [[1, 2, 3], [4]] [5, 6] = [3, 1, 2, 3, 1, 4, 0, 5, 6] := by decide
example : parse [3, 1, 2, 3, 1, 4, 0, 5, 6] = some ([[1, 2, 3], [4]], [5, 6]) := by decide

-- The final chunk may be empty, and may follow no other chunk.
example : parse [0] = some ([], []) := by decide

-- A zero length in a longer encoding also ends the chunks.
example : parse [0x40, 0x00, 7, 8] = some ([], [7, 8]) := by decide
example : parse [1, 4, 0x80, 0, 0, 0, 7] = some ([[4]], [7]) := by decide

-- Truncated streams: no zero length, a chunk shorter than its length, a cut length.
example : parse [] = none := by decide
example : parse [1, 4] = none := by decide
example : parse [5, 1, 2] = none := by decide
example : parse [1, 4, 0x40] = none := by decide

-- A stream of 2000 chunks.
example : (parse (encodeStream (List.replicate 2000 [7]) [9])).map (fun p => (p.1.length, p.2)) =
    some (2000, [9]) := by decide +kernel

end ChunkedOhttp.Examples
