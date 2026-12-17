/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.RightDerivativeMatching

open RegularExpression

-- A nonsymmetric word distinguishes right derivatives from left derivatives.
example : ((char false * char true).rightDeriv true).matchFromRight [false] = true := by decide
example : (char false * char true).matchFromRight [true, false] = false := by decide

-- A nullable right factor can supply the last letter or be empty.
example : (char false * (char true).star).matchFromRight [false] = true := by decide
example : (char false * (char true).star).matchFromRight [false, true, true] = true := by decide
example : (1 : RegularExpression Bool).matchFromRight [] = true := rfl
