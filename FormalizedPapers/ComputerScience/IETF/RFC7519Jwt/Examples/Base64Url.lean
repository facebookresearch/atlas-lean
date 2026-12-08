/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7519Jwt.Base64Url

/-! Kernel-checked base64url cases: RFC vectors and strict rejections. -/

namespace JwtTest

open Jose Rfc7519.Jwt

/-- RFC 4648 §10 vectors, written without padding as RFC 7515 §2 requires. -/
theorem rfc4648_vectors :
    [B64.encode (octets "f"), B64.encode (octets "fo"), B64.encode (octets "foo"),
      B64.encode (octets "foob"), B64.encode (octets "fooba"), B64.encode (octets "foobar")] =
    [octets "Zg", octets "Zm8", octets "Zm9v", octets "Zm9vYg", octets "Zm9vYmE",
      octets "Zm9vYmFy"] := by decide +kernel

/-- RFC 7515 Appendix A.1.1: the encoded JWS Protected Header. -/
theorem rfc7515_a11_header :
    B64.encode (octets "{\"typ\":\"JWT\",\r\n \"alg\":\"HS256\"}") =
      octets "eyJ0eXAiOiJKV1QiLA0KICJhbGciOiJIUzI1NiJ9" := by decide +kernel

/-- The strict decoder rejects padding, a dangling character, a non-alphabet octet and
non-zero pad bits; the lenient-pad variant accepts only the last. -/
theorem strict_rejections :
    B64.decode (octets "Zg==") = none ∧ B64.decode (octets "Zm9vY") = none ∧
      B64.decode (octets "Zm9v!") = none ∧ B64.decode (octets "Zh") = none ∧
      B64.decodeWith false (octets "Zh") = some (octets "f") := by decide +kernel

end JwtTest
