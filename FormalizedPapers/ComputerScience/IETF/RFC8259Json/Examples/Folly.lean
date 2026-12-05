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
# folly `parseJson`: what it accepts beyond RFC 8259, and its limits

Each `Spec.accepts … = false` beside a folly result is a kernel-checked
divergence witness (IMPLEMENTATION.md, divergence table).
-/

namespace Rfc8259JsonTest.FollyTests

open Rfc8259Json Spec
open scoped Rfc8259Json Rfc8259JsonTest

/-- `parseJson` with default options. -/
def P (s : List Char) : Except Folly.Err Folly.FValue := Folly.parseJson {} s

/-- `k` nested arrays. -/
def nest (k : Nat) : List Char := List.replicate k '[' ++ List.replicate k ']'

/-! Numbers RFC 8259 §6 does not allow. -/
example : accepts (chars! "01") = false ∧ P (chars! "01") = .ok (.num (.int 1)) := by decide +kernel
example : accepts (chars! "-01") = false ∧ P (chars! "-01") = .ok (.num (.int (-1))) := by decide +kernel
example : accepts (chars! "1.") = false ∧ P (chars! "1.") = .ok (.num (.double (chars! "1."))) := by decide +kernel
example : accepts (chars! "1.e5") = false ∧ P (chars! "1.e5") = .ok (.num (.double (chars! "1.e5"))) := by
  decide +kernel
example : accepts (chars! "NaN") = false ∧ P (chars! "NaN") = .ok (.num .nan) := by decide +kernel
example : accepts (chars! "Infinity") = false ∧ P (chars! "Infinity") = .ok (.num .posInf) := by decide +kernel
example : accepts (chars! "-Infinity") = false ∧ P (chars! "-Infinity") = .ok (.num .negInf) := by decide +kernel
/-- A malformed exponent throws `ConversionError`, not `json::parse_error`. -/
example : P (chars! "1e") = .error .conversionError := by decide +kernel
example : P (chars! "[1.5e+]") = .error .conversionError := by decide +kernel
example : P (chars! "-") = .error .parseError := by decide +kernel
/-- An integer outside `int64_t` throws `ConversionError`. -/
example : accepts (chars! "9223372036854775808") = true ∧
    P (chars! "9223372036854775808") = .error .conversionError := by decide +kernel
example : P (chars! "-9223372036854775808") = .ok (.num (.int (-9223372036854775808))) := by decide +kernel
/-- With `double_fallback` it is a double. -/
example : Folly.parseJson { doubleFallback := true } (chars! "9223372036854775808") =
    .ok (.num (.double (chars! "9223372036854775808"))) := by decide +kernel
/-- `-0` is the integer 0. -/
example : P (chars! "-0") = .ok (.num (.int 0)) := by decide +kernel

/-! Strings RFC 8259 §7 does not allow: unescaped controls, NUL included. -/
example : accepts (chars! "\"\x01\"") = false ∧ P (chars! "\"\x01\"") = .ok (.str ['\x01']) := by decide +kernel
example : accepts (chars! "\"\x00\"") = false ∧ P (chars! "\"\x00\"") = .ok (.str ['\x00']) := by decide +kernel
example : P (chars! "\"\\uDEAD\"") = .error .parseError := by decide +kernel
example : P (chars! "\"\\uD834\\uDD1E\"") = .ok (.str [Char.ofNat 0x1D11E]) := by decide +kernel

/-! Text after the value: anything after a NUL is ignored. -/
example : accepts (chars! "1\x00junk") = false ∧ P (chars! "1\x00junk") = .ok (.num (.int 1)) := by decide +kernel
example : accepts (chars! "{}\x00{\"evil\":1}") = false ∧
    P (chars! "{}\x00{\"evil\":1}") = .ok (.obj []) := by decide +kernel
example : P (chars! "1 2") = .error .parseError := by decide +kernel

/-! Repeated names: the last value (the list order is the model's; a `dynamic`
object has none); `validate_keys` refuses. -/
example : P (chars! "{\"a\":1,\"b\":2,\"a\":3}") =
    .ok (.obj [(['a'], .num (.int 3)), (['b'], .num (.int 2))]) := by decide +kernel
example : Folly.parseJson { validateKeys := true } (chars! "{\"a\":1,\"a\":2}") = .error .parseError := by
  decide +kernel

/-! Trailing commas only with `allow_trailing_comma`. -/
example : P (chars! "[1,]") = .error .parseError := by decide +kernel
example : Folly.parseJson { allowTrailingComma := true } (chars! "[1,]") = .ok (.arr [.num (.int 1)]) := by
  decide +kernel
example : Folly.parseJson { allowTrailingComma := true } (chars! "{\"a\":1,}") =
    .ok (.obj [(['a'], .num (.int 1))]) := by decide +kernel

/-! `recursion_limit` 100 admits 101 nested arrays, and a member key counts as a level. -/
example : (P (nest 101)).toBool = true := by decide +kernel
example : P (nest 102) = .error .parseError := by decide +kernel
example : (P (List.replicate 100 '[' ++ chars! "{}" ++ List.replicate 100 ']')).toBool = true := by
  decide +kernel
example : P (List.replicate 100 '[' ++ chars! "{\"a\":1}" ++ List.replicate 100 ']') = .error .parseError := by
  decide +kernel

/-! The generator: `escapeString` output (default options). -/
example : Folly.escapeString ['"', '\\', '\x01', '\n', 'é'] = chars! "\"\\\"\\\\\\u0001\\né\"" := by
  decide +kernel

end Rfc8259JsonTest.FollyTests
