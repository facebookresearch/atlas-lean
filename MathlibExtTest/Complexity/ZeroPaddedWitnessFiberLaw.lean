/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.ZeroPaddedWitnessFiberLaw
public meta import MathlibExt.Complexity.ZeroPaddedWitnessFiberLaw

open WitnessPadding
#guard originals [false,false,true] == [[false,false,true],[false,true],[true]]
#guard (originals [false,false,false]).length == 4
#guard (originals ([] : List Bool)).length == 1
