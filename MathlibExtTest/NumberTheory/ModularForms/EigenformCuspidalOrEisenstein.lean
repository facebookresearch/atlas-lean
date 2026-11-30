/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EigenformCuspidalOrEisenstein

open MetaMathlibExt

-- An eigenform is a cusp form or has Eisenstein eigenvalues.
#check @EisensteinBasis.cuspForm_or_eisenstein
