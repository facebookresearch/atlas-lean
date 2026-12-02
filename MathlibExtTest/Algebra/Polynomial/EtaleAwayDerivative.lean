/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.Polynomial.EtaleAwayDerivative

/-! Tests for `MathlibExt.Algebra.Polynomial.EtaleAwayDerivative`. -/

open Polynomial

namespace MathlibExtTest.EtaleAwayDerivative

-- The general statement.
example {k : Type*} [Field k] (p : k[X]) (hp : 0 < p.natDegree) :
    ((algebraMap k[X] (Localization.Away (derivative p))).comp (compRingHom p)).Etale :=
  etale_awayDerivative p hp

-- `z ↦ z ^ 2` over `ℚ`, étale away from `z = 0`.
example : ((algebraMap ℚ[X] (Localization.Away (derivative (X ^ 2 : ℚ[X])))).comp
    (compRingHom (X ^ 2))).Etale :=
  etale_awayDerivative _ (by rw [natDegree_X_pow]; norm_num)

-- The identity `z ↦ z`, with derivative `1`.
example : ((algebraMap ℚ[X] (Localization.Away (derivative (X : ℚ[X])))).comp
    (compRingHom X)).Etale :=
  etale_awayDerivative _ (by rw [natDegree_X]; norm_num)

end MathlibExtTest.EtaleAwayDerivative
