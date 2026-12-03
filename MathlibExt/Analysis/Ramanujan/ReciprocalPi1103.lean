/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.Ramanujan.ReciprocalPiSeries
import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.ArithmeticKBridge
import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.FiniteCertificateReduction

/-!
# Ramanujan's 1103 formula for the reciprocal of π

`hasSum_ramanujan1103_inv_pi`: the series with terms
`(4n)! (1103 + 26390n) / ((n!)⁴ 396^(4n))`, scaled by `2√2/9801`, sums to `1/π`.

The analytic proof and the integer divisibility certificate use different representations of the
Russell polynomial. Both equal the printed polynomial in Appendix I of Guillera's paper; hence
their tangent derivations agree as operators on real functions.

The supporting modules are in `MathlibExt.Analysis.Ramanujan.ReciprocalPi1103`:
* `ClausenFormal`, `ClausenAnalytic`, `Legendre`, `Cusp`: Clausen's square, the normalized
  Wronskian (Legendre relation) and the logarithmic expansion at `0` for `₂F₁(1/4, 3/4; 1; ·)`.
* `Russell29`, `RussellCuspGeneric`, `RussellCusp`, `BranchSelector`: the printed degree-29
  polynomial, the cusp and local coordinates, and the selection of the analytic branch.
* `PolyCert`, `Russell29K`, `ArithmeticKBridge`: the exact polynomial divisibility
  `K = P · Q`, with all witness arithmetic checked by the kernel.
* `RussellKPullback`, `CuspKTransfer`, `RussellKAssembly`: the algebraic identity forces the
  differential equation and the hypergeometric transformation on the correct branch.
* `HypergeometricReduction`, `Specialization`: termwise differentiation and the conversion to
  the factorial series at the singular value.

Sources: S. Ramanujan, *Modular equations and approximations to π* (1914), equation (44);
J. Guillera, *The fastest series for 1/π due to Ramanujan. Proofs from modular polynomials*,
https://arxiv.org/abs/1911.03968v13, §§1–4 and Appendix I.
-/

@[expose] public section

namespace Ramanujan1103
open Guillera1103 Selector

private theorem same_russell_polynomial : (Russell29.P : ℝ → ℝ → ℝ) = Russell29K.P := by
  funext u v
  calc Russell29.P u v = Russell29.Pprinted u v := Russell29.P_eq_printed u v
    _ = Russell29K.Pprinted u v := rfl
    _ = Russell29K.P u v := (Russell29K.P_eq_printed u v).symm

private theorem same_tangent_operator : tangentOp = Russell29K.Dop := by
  funext f u v
  unfold tangentOp Russell29K.Dop
  rw [same_russell_polynomial]

private theorem russell_tangent_vanishing : tangentVanishing := by
  intro u v huv
  rw [same_russell_polynomial] at huv
  simp only [same_tangent_operator]
  exact Russell29K.RussellK_vanishes_on_P u v huv

end Ramanujan1103

namespace MathlibExt.Analysis.Ramanujan

/-- **Ramanujan's 1103 formula for the reciprocal of π.** The series with terms
`(4n)! (1103 + 26390n) / ((n!)⁴ 396^(4n))`, scaled by `2√2/9801`, sums to `1/π`.

Source: S. Ramanujan, *Modular equations and approximations to π* (1914), equation (44).
The proof follows J. Guillera, *The fastest series for 1/π due to Ramanujan. Proofs from modular
polynomials*, §§1–4 and Appendix I, arXiv:1911.03968v13. -/
theorem hasSum_ramanujan1103_inv_pi :
    HasSum (fun n : ℕ => (2 * Real.sqrt 2 / 9801) * ramanujan1103Term n) Real.pi⁻¹ :=
  Ramanujan1103.hasSum_1103_of_tangent_vanishing Ramanujan1103.russell_tangent_vanishing

end MathlibExt.Analysis.Ramanujan
