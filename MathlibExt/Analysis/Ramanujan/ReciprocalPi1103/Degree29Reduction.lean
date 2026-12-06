/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.AnalyticMultiplier
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.ClausenAnalytic

/-!
# Ramanujan's sum from a degree-29 period transformation

Clausen’s identity turns the weighted series into a period and its derivative. The Legendre
relation evaluates their combination at the complementary periods of degree 29.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103
open Filter Set MathlibExt.Analysis.Ramanujan
open scoped Topology

/- At the complementary point, the degree-29 transformation with multiplier `1/√29` and
derivative `−8824/29` gives Ramanujan’s sum `1/π`. -/
theorem hasSum_ramanujan1103_of_degree29 {A B M : ℝ → ℝ} {u : ℝ}
    (a : A u = alpha) (b : B u = beta) (m : M u = 1 / Real.sqrt 29)
    (da : HasDerivAt A (1 / 9801) u) (db : HasDerivAt B (1 / 9801) u)
    (dm : HasDerivAt M (-(8824 : ℝ) / 29) u)
    (modular : (fun x => quarterF (A x)) =ᶠ[𝓝 u] (fun x => M x * quarterF (B x))) :
    HasSum (fun n : ℕ => (2 * Real.sqrt 2 / 9801) * ramanujan1103Term n) Real.pi⁻¹ := by
  apply hasSum_of_analytic_identities _ _ a b m da db dm modular
  · filter_upwards [isOpen_Ioo.mem_nhds alpha_in_interval] with x hx
    have h2 : (1 - Real.sqrt 2) / 2 < x := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2, hx.1]
    exact (Clausen1103.clausen_relation x h2 hx.2).symm
  · exact Legendre14.legendre_relation_ordinaryHypergeometric alpha_in_interval.1
      (alpha_in_interval.2.trans (by norm_num))

end Ramanujan1103

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
