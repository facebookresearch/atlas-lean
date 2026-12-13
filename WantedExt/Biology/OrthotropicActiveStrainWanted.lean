/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace WantedExt.Biology.OrthotropicActiveStrainWanted

open Matrix

structure ActiveStrain where
  γf : ℝ
  γs : ℝ
  γn : ℝ
  FA : Matrix (Fin 3) (Fin 3) ℝ

/-- **Orthotropic active strain with sheetlet thickening.** In the active-strain split
`F = FE * FA`, the active part for cardiac tissue with orthonormal material fibre, sheetlet
and sheetlet-normal vectors `f0`, `s0`, `n0` is
`FA = 1 + γf • vecMulVec f0 f0 + γs • vecMulVec s0 s0 + γn • vecMulVec n0 n0`,
with `γf = ξf`, `γn = κ * ξf` and `γs = 1 / ((1 + γf) * (1 + γn)) - 1`,
for cellular shortening `ξf` and coupling constant `κ > 0` with
`0 < (1 + ξf) * (1 + κ * ξf)`. On this page `f0`, `s0`, `n0` are orthonormal and
`(1 + γf) * (1 + γn) > 0`.

Source: S. Rossi, T. Lassila, R. Ruiz-Baier, A. Sequeira and A. Quarteroni,
"Thermodynamically consistent orthotropic activation model capturing ventricular systolic wall
thickening in cardiac electromechanics", European Journal of Mechanics A/Solids 48 (2014),
129–142, https://doi.org/10.1016/j.euromechsol.2013.10.009, pp. 131–133, Sections 2.2–2.3,
equation (9). -/
def_wanted orthotropicActiveStrain (f0 s0 n0 : Fin 3 → ℝ)
    (horth : dotProduct f0 f0 = 1 ∧ dotProduct s0 s0 = 1 ∧ dotProduct n0 n0 = 1 ∧
      dotProduct f0 s0 = 0 ∧ dotProduct f0 n0 = 0 ∧ dotProduct s0 n0 = 0)
    (ξf κ : ℝ) (hκ : 0 < κ) (hpos : 0 < (1 + ξf) * (1 + κ * ξf)) :
    { result : ActiveStrain //
      result.γf = ξf ∧
      result.γn = κ * ξf ∧
      result.γs = 1 / ((1 + result.γf) * (1 + result.γn)) - 1 ∧
      result.FA = 1 + result.γf • vecMulVec f0 f0 +
        result.γs • vecMulVec s0 s0 + result.γn • vecMulVec n0 n0 }

end WantedExt.Biology.OrthotropicActiveStrainWanted
