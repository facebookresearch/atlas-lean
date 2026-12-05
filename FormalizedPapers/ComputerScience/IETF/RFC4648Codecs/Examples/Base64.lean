/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Spec.Base64
import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Model.Base64
import FormalizedPapers.ComputerScience.IETF.RFC4648Codecs.Relation.Base64

/-! RFC 4648 §10 test vectors, through the specification and the folly scalar model, and the
base64 divergences. -/

namespace FollyCodecTest.Base64


open FollyCodec.Spec.Base64 FollyCodec.Model.Base64

/-- `(input, base64)` pairs of RFC 4648 §10. -/
def vectors : List (List UInt8 × List UInt8) := [
  ([], []),
  ([102], [90, 103, 61, 61]),
  ([102, 111], [90, 109, 56, 61]),
  ([102, 111, 111], [90, 109, 57, 118]),
  ([102, 111, 111, 98], [90, 109, 57, 118, 89, 103, 61, 61]),
  ([102, 111, 111, 98, 97], [90, 109, 57, 118, 89, 109, 69, 61]),
  ([102, 111, 111, 98, 97, 114], [90, 109, 57, 118, 89, 109, 70, 121])]

/-- The URL-safe forms without padding. -/
def urlVectors : List (List UInt8 × List UInt8) :=
  vectors.map (fun (a, e) => (a, e.filter (fun c => !decide (c = 61))))

theorem rfc4648_vectors_spec :
    vectors.all (fun (a, e) => decide (FollyCodec.Spec.Base64.encode std true a = e) &&
      decide (FollyCodec.Spec.Base64.decode std true e = some a)) = true := by decide +kernel

theorem rfc4648_vectors_folly :
    vectors.all (fun (a, e) => decide (FollyCodec.Model.Base64.encode false a = e) &&
      decide (FollyCodec.Model.Base64.decode e = (true, a))) = true := by decide +kernel

theorem rfc4648_vectors_url :
    urlVectors.all (fun (a, e) => decide (FollyCodec.Model.Base64.encode true a = e) &&
      decide (FollyCodec.Model.Base64.urlDecode e = (true, a)) &&
      decide (FollyCodec.Spec.Base64.decode url false e = some a)) = true := by
  decide +kernel

/-- DB1: the scalar URL decoder (`base64URLDecodeScalar`) ignores nonzero pad bits, so `QR` and
`QQ` both decode to `A`; the scalar decoder (`base64DecodeScalar`) rejects `QR==` as RFC 4648
§3.5 allows. -/
theorem db1_pad_bits :
    urlDecode [81, 82] = (true, [65]) ∧ urlDecode [81, 81] = (true, [65]) ∧
      FollyCodec.Spec.Base64.decode url false [81, 82] = none ∧
      (FollyCodec.Model.Base64.decode [81, 82, 61, 61]).1 = false := by decide +kernel

/-- DB2: the scalar URL decoder accepts the base64 alphabet too, mixed with base64url (`-_+/` is
`fb ff bf`); RFC 4648 §3.3 rejects characters outside the base alphabet unless the referring
specification says otherwise. -/
theorem db2_mixed_alphabet :
    urlDecode [45, 95, 43, 47] = (true, [0xfb, 0xff, 0xbf]) ∧
      FollyCodec.Spec.Base64.decode url false [45, 95, 43, 47] = none ∧
      FollyCodec.Spec.Base64.decode url true [45, 95, 43, 47] = none := by decide +kernel

/-- DB3: the scalar URL decoder accepts both the padded and the unpadded form. -/
theorem db3_optional_padding :
    urlDecode [81, 81, 61, 61] = (true, [65]) ∧ urlDecode [81, 81] = (true, [65]) ∧
      FollyCodec.Spec.Base64.decode url false [81, 81, 61, 61] = none ∧
      FollyCodec.Spec.Base64.decode url true [81, 81] = none := by decide +kernel

/-- Padding in the middle, a lone padding group, excess padding at the end (`QQ===`; RFC 4648
§3.3 lets a decoder ignore it) and a length of 4k + 1 are errors for both scalar decoders. -/
theorem rejections :
    (FollyCodec.Model.Base64.decode [81, 81, 61, 61, 81, 81, 61, 61]).1 = false ∧ (urlDecode [81,
        81, 61, 61, 81, 81]).1 = false ∧
      (FollyCodec.Model.Base64.decode [61, 61, 61, 61]).1 = false ∧ (urlDecode [61, 61, 61, 61]).1 = false ∧
      (urlDecode [81, 85, 74, 68, 82]).1 = false ∧ (FollyCodec.Model.Base64.decode [81, 85, 74, 68, 82]).1 = false ∧
      (FollyCodec.Model.Base64.decode [81, 81, 61, 61, 61]).1 = false ∧ (urlDecode [81, 81, 61, 61, 61]).1 = false := by
  decide +kernel

/-- `base64PHPStrictDecode` is the padded strict decoder after removing whitespace: it rejects
the unpadded `QQ`. -/
theorem php_strict :
    phpStrictDecode [81, 32, 81, 61, 10, 61] = (true, [65]) ∧ (phpStrictDecode [81, 81]).1 = false := by
  decide +kernel

end FollyCodecTest.Base64
