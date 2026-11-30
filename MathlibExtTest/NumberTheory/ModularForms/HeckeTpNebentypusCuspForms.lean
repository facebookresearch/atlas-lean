/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeTpNebentypusCuspForms

-- `T_p` on cusp forms with character: the character and the `q`-coefficients of `T_p g`.
#check @CuspForm.hasNebentypus_heckeT_and_qCoeff

-- On cusp forms, `CuspForm.heckeT` is `ModularForm.heckeTGamma1`.
#check @CuspForm.toModularFormₗ_heckeT
