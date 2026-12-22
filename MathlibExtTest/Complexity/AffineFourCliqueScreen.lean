/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.AffineFourCliqueScreen
public meta import MathlibExt.Complexity.AffineFourCliqueScreen

open CliqueScreen
private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
#guard edge (p:=5) (2,1) ⟨(0,3),by decide⟩ == ((0,1),(3,2))
example := screen (p:=5) (by decide)
