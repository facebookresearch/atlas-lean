/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.HesseFermatWeierstrass

open MetaMathlibExt

example : ∀ x y : ℚ, 9*x^3+y^3+(-2*x-y)^3-6*x*y*(-2*x-y)=x^3 :=
  (fermat_hesse_cubic_weierstrass ℚ).2.2.1
