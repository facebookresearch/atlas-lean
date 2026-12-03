/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Ramanujan.ReciprocalPiSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Ramanujan's 1103 series for the reciprocal of π

Equation (44) identifies the scaled sum with $1/\pi$. The term estimates prove convergence;
the evaluation itself is stated here as a wanted theorem.
-/

namespace MathlibExt.Analysis.Ramanujan

/-- **Ramanujan's 1103 formula for the reciprocal of π.** The series with terms
`(4n)! (1103 + 26390n) / ((n!)⁴ 396^(4n))`, scaled by `2√2/9801`, sums to `1/π`.

Source: S. Ramanujan, *Modular equations and approximations to π*, Quarterly Journal of
Mathematics 45 (1914), 350–372, equation (44).

Source: J. M. Borwein and P. B. Borwein, *Pi and the AGM* (Wiley, 1987), for a proof. -/
public theorem_wanted hasSum_ramanujan1103_inv_pi :
    HasSum (fun n : ℕ => (2 * Real.sqrt 2 / 9801) * ramanujan1103Term n) Real.pi⁻¹

end MathlibExt.Analysis.Ramanujan
