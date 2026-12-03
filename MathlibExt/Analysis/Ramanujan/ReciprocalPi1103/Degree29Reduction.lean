/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.AnalyticMultiplier
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.ClausenAnalytic

/-! # Assembly of Ramanujan's 1103 formula from a degree-29 transformation

The analytic identities of Clausen and Legendre are proved, not premises of this reduction.
-/

@[expose] public section

namespace Ramanujan1103
open Filter Set MathlibExt.Analysis.Ramanujan
open scoped Topology

lemma alpha_in_interval : alpha ∈ Ioo 0 (1/2) := by
  dsimp [alpha]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 29 by norm_num)
  have hs0 : 0 < Real.sqrt 29 := by positivity
  constructor
  · by_contra! hn
    have hbad : (9801:ℝ) ≤ 1820 * Real.sqrt 29 := by linarith
    have := mul_self_le_mul_self (show (0:ℝ) ≤ 9801 by norm_num) hbad
    nlinarith
  · linarith

/-- The full formula follows from the degree-29 multiplier and its derivative on the actual
analytic branch. No Clausen, Wronskian or convergence hypothesis is needed. -/
theorem hasSum_ramanujan1103_of_degree29 {A B M : ℝ → ℝ} {u : ℝ}
    (a : A u = alpha) (b : B u = beta) (m : M u = 1 / Real.sqrt 29)
    (da : HasDerivAt A (1/9801) u) (db : HasDerivAt B (1/9801) u)
    (dm : HasDerivAt M (-(8824:ℝ)/29) u)
    (modular : (fun x => quarterF (A x)) =ᶠ[𝓝 u] (fun x => M x * quarterF (B x))) :
    HasSum (fun n : ℕ => (2 * Real.sqrt 2 / 9801) * ramanujan1103Term n) Real.pi⁻¹ := by
  apply hasSum_of_analytic_identities _ _ a b m da db dm modular
  · filter_upwards [isOpen_Ioo.mem_nhds alpha_in_interval] with x hx
    rw [show quarterF x ^ 2 = _ from Clausen1103.clausen_relation x hx.1 hx.2]
    apply tsum_congr
    intro n; unfold coeff; dsimp [zOf]; ring
  · exact Legendre14.legendre_relation_ordinaryHypergeometric alpha_in_interval.1
      (alpha_in_interval.2.trans (by norm_num))

end Ramanujan1103
