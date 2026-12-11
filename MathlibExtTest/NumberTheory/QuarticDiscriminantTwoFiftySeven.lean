/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuarticDiscriminantTwoFiftySeven

open MetaMathlibExt Polynomial

example : let f : ℚ[X] := X^4+X^2+X+1; let t := AdjoinRoot.root f
    Algebra.trace ℚ _ (t^6)=7 := quartic_discriminant_257.2.1 (6:Fin 7)
