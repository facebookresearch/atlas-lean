/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinHecke

open MetaMathlibExt

-- The Eisenstein coefficients satisfy the Hecke recurrence.
#check @EisensteinHecke.isHeckeRec_eisCoeff
