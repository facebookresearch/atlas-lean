/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.FueledOracle

/-!
# Tests of the oracle encodings

A framed bit list is the bit encoding of the list, and a pair of lists decodes from its encoding.
-/

open Cslib.Complexity.PolynomialEncoding.Fueled Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.BitstringEncoding

example : frameBits [true, false] = bitEncode [true, false] := frameBits_eq _

example (l : List Bool) : unframeBits (bitEncode l) = l := unframeBits_encode l

example (a b : List Bool) : decPair (bitEncode (a, b)) = (a, b) := decPair_encode (a, b)
