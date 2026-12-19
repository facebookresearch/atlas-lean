/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.FibonacciForbiddenBasis
public meta import MathlibExt.Combinatorics.Words.FibonacciForbiddenBasis

open ForbiddenBasis
example : occurs [true,false,true] := ⟨3,by decide⟩
example : occurs [] := ⟨0,by decide⟩
example : ¬ forbidden [false] := fun h => h.1 ⟨0,by decide⟩
