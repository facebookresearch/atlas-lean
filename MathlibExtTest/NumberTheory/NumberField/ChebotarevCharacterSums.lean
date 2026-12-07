/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.ChebotarevCharacterSums

open MetaMathlibExt

-- The prime sums of a nontrivial character are small compared with `∑_p p^{-x}`.
#check @ChebotarevCharacterSums.norm_tsum_le_of_chebotarev
#check @ChebotarevCharacterSums.exists_frobValue
