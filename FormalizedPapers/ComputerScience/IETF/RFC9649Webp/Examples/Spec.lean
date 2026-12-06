/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9649Webp.Spec

/-!
# RFC 9649 canvas-size cases
-/

namespace OracleReuseTest.WebP

open OracleReuse.WebP

/-- The first octets of a file whose first chunk is `fourcc` with `payload`: a header prefix, not a
complete file. The RIFF and chunk size fields are fixed and not checked against the length. -/
def file (fourcc payload : List UInt8) : List UInt8 :=
  riff ++ [0x24, 0, 0, 0] ++ webp ++ fourcc ++ [0x18, 0, 0, 0] ++ payload

/-- A lossy key frame of 400 × 300, then the same with scale fields 1 and 2, which do not change
the size (RFC 6386 §9.1), and a 1 × 1 key frame of version 3. -/
theorem lossy :
    canvasSize (file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x90, 0x01, 0x2c, 0x01]) =
      some (400, 300) ∧
    canvasSize (file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x90, 0x41, 0x2c, 0x81]) =
      some (400, 300) ∧
    canvasSize (file vp8 [0x16, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x01, 0x00, 0x01, 0x00]) =
      some (1, 1) := by
  decide

/-- An interframe tag, a tag of version 4, a wrong start code, a zero width, a zero height, a
zero width under scale 1 (field `00 40`), and a cut-short frame header have no size (RFC 6386
§9.1, and the reference decoder of §20.4). -/
theorem lossy_rejected :
    canvasSize (file vp8 [0x11, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x90, 0x01, 0x2c, 0x01]) = none ∧
    canvasSize (file vp8 [0x18, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x90, 0x01, 0x2c, 0x01]) = none ∧
    canvasSize (file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2b, 0x90, 0x01, 0x2c, 0x01]) = none ∧
    canvasSize (file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x00, 0x00, 0x01, 0x00]) = none ∧
    canvasSize (file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x01, 0x00, 0x00, 0x00]) = none ∧
    canvasSize (file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x00, 0x40, 0x01, 0x00]) = none ∧
    canvasSize (file vp8 [0x10, 0x02, 0x00, 0x9d, 0x01, 0x2a, 0x90, 0x01, 0x2c]) = none := by
  decide

/-- Lossless: 400 × 300 with and without the alpha hint, and the largest size, 16384 × 16384
(§3.4). -/
theorem lossless :
    canvasSize (file vp8l [0x2f, 0x8f, 0xc1, 0x4a, 0x00]) = some (400, 300) ∧
    canvasSize (file vp8l [0x2f, 0x8f, 0xc1, 0x4a, 0x10]) = some (400, 300) ∧
    canvasSize (file vp8l [0x2f, 0xff, 0xff, 0xff, 0x0f]) = some (16384, 16384) := by
  decide

/-- Lossless: a nonzero version, a wrong signature and a cut-short header have no size
(§3.4). -/
theorem lossless_rejected :
    canvasSize (file vp8l [0x2f, 0xff, 0xff, 0xff, 0x2f]) = none ∧
    canvasSize (file vp8l [0x2e, 0x8f, 0xc1, 0x4a, 0x00]) = none ∧
    canvasSize (file vp8l [0x2f, 0x8f, 0xc1, 0x4a]) = none := by
  decide

/-- Extended: a cut-short header has no size. -/
theorem extended_rejected :
    canvasSize (file vp8x [0x10, 0, 0, 0, 0x8f, 0x01, 0x00, 0x2b, 0x01]) = none := by
  decide

/-- Extended: 400 × 300, and the canvas bound of §2.7: 65536 × 65535 pixels is within
`2 ^ 32 - 1` and 65536 × 65537 is not. -/
theorem extended :
    canvasSize (file vp8x [0x10, 0, 0, 0, 0x8f, 0x01, 0x00, 0x2b, 0x01, 0x00]) =
      some (400, 300) ∧
    canvasSize (file vp8x [0, 0, 0, 0, 0xff, 0xff, 0x00, 0xfe, 0xff, 0x00]) =
      some (65536, 65535) ∧
    canvasSize (file vp8x [0, 0, 0, 0, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01]) = none := by
  decide

/-- Not RIFF, not WEBP, and a first chunk of another kind have no size. -/
theorem not_webp_files :
    canvasSize ([0x52, 0x49, 0x46, 0x58] ++ (file vp8x [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).drop 4) =
      none ∧
    canvasSize (riff ++ [0x24, 0, 0, 0] ++ [0x57, 0x41, 0x56, 0x45] ++ vp8x ++
      [0x18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) = none ∧
    canvasSize (file [0x41, 0x4c, 0x50, 0x48] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) = none := by
  decide

end OracleReuseTest.WebP
