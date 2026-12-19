/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.PermanentExactImageLedger
public meta import MathlibExt.Complexity.PermanentExactImageLedger

open ImagePermanent
private def a : Matrix Bool Bool Nat := fun r c => if r=c then 2 else 1
#guard mass a Finset.univ == 5
#guard mass a {false} == 2
#guard mass a ∅ == 0
