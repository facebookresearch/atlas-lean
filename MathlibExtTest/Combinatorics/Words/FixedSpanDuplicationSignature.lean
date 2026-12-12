/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.FixedSpanDuplicationSignature
public meta import MathlibExt.Combinatorics.Words.FixedSpanDuplicationSignature

open SpanCopy
#guard code [true,false] [true,false,false] == [false,false,true]
#guard signature [false,true] [true,false,true] ==
  signature [false,true] [true,false,true,false,true]
example : ∃ z,Relation.ReflTransGen (Copy [false,true]) [true,false,true] z ∧
    Relation.ReflTransGen (Copy [false,true]) [true,false,true,false,true] z :=
  ((classify [false,true] (by decide) _).1 _).1 (by decide)
#guard signature [false,true] [true,false,true] != signature [false,true] [false,false,true]
