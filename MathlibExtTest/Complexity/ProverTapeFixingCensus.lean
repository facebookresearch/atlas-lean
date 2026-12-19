/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.ProverTapeFixingCensus
public meta import MathlibExt.Complexity.ProverTapeFixingCensus

open ProverTapes
private def ask (_ : Unit) (_ : List (Unit × Bool)) := ()
private def answer (p : Bool) (_ : List (Unit × Bool)) (_ : Unit) := p
private def ok (_ : Unit) (h : List (Unit × Bool)) := h.head?.any (·.2)
#guard wins [()] ask answer ok 2 true == 1
#guard wins [()] ask answer ok 2 false == 0
