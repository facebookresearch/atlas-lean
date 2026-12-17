/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.FermatQuarticWeierstrassCharts

open MetaMathlibExt

-- The chart includes the quartic point (0,1), whose image is (2,0).
example : ∃ e : {P : ℚ × ℚ // P.2^2=P.1^4+1} ≃
    {P : ℚ × ℚ // P.2^2=P.1^3+(-4)*P.1 ∧ P.1≠0}, (e ⟨(0,1),by decide +kernel⟩).val=(2,0) := by
  obtain ⟨e,h,_⟩ := fermat_quartic_weierstrass_charts.1
  have H := h ⟨(0,1),by decide +kernel⟩
  exact ⟨e,Prod.ext (by simpa using H.1) (by simpa using H.2)⟩
