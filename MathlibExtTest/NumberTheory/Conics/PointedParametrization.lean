/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Conics.PointedParametrization

example (D c u v : ℚ) (hd : ¬IsSquare D) (hc : c ≠ 0) (h : u^2-D*v^2=c) :
    ((Rat.pointedNormConicEquiv D c u v hd hc h) none).val = (-u,-v) := by
  exact Rat.pointedNormConicEquiv_apply D c u v hd hc h none
