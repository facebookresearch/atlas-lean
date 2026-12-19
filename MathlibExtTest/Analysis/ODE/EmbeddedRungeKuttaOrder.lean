/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.EmbeddedRungeKuttaOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.ODE

open MathlibExt.Analysis.ODE.RungeKutta Asymptotics
open scoped Topology ContDiff

-- The lower Bogacki–Shampine weights fail the third-order algebraic condition `∑ b c² = 1/3`:
-- the sum is `3/8`, whereas the higher weights satisfy it.
example : ∑ i, bogackiShampine.lower.b i * bogackiShampine.lower.c i ^ 2 = 3 / 8 ∧
    ∑ i, bogackiShampine.higher.b i * bogackiShampine.higher.c i ^ 2 = 1 / 3 := by
  constructor <;>
    norm_num [bogackiShampine, EmbeddedPair.higher, ExplicitRK.c, Fin.sum_univ_four]

-- An order is also every smaller order.
example {s : ℕ} {rk : ExplicitRK s} (h : HasLocalOrder rk 3) : HasLocalOrder rk 1 :=
  h.mono (by norm_num)

-- The orders of a pair specialize to the reference interface along an actual solution: for
-- `u' = u` from `u = 1` (solution `exp`), an embedded pair of orders 2 and 3 has an error
-- estimate of order `h³` at positive steps.
example (hP : IsEmbeddedPair bogackiShampine 2) :
    (fun δ => bogackiShampine.errorEstimate (fun _ (u : ℝ) => u) 0 (Real.exp 0) δ)
      =O[𝓝[>] 0] fun δ => δ ^ 3 :=
  hP.errorEstimate_isBigO (f := fun _ (u : ℝ) => u) contDiff_snd
    (Filter.Eventually.of_forall fun τ => Real.hasDerivAt_exp τ)

-- The estimate tracks the norm of the lower local error to order `h⁴` along the same solution.
example (hP : IsEmbeddedPair bogackiShampine 2) :
    (fun δ => bogackiShampine.errorEstimate (fun _ (u : ℝ) => u) 0 (Real.exp 0) δ -
        ‖Real.exp (0 + δ) -
          (bogackiShampine.candidates (fun _ (u : ℝ) => u) 0 (Real.exp 0) δ).1‖)
      =O[𝓝[>] 0] fun δ => δ ^ 4 :=
  hP.errorEstimate_sub_defect_isBigO (f := fun _ (u : ℝ) => u) contDiff_snd
    (Filter.Eventually.of_forall fun τ => Real.hasDerivAt_exp τ)

end MathlibExtTest.Analysis.ODE
