/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Geometry.IsotropicConstant

/-!
# Sharp convex-body isotropic constant conjecture

Records the open sharp-value conjecture `bodySupremum = ENNReal.ofReal (Real.exp (-1))`
($\sup_{n \ge 1} L_n^{\mathrm{body}} = 1/e$, optimization constant `20b`) as a
`theorem_wanted` target reusing `MathlibExt.Probability.IsotropicConstant.bodySupremum`.
-/

@[expose] public section

namespace MathlibExt.Probability.IsotropicConstantSharpConjectureWanted

open MathlibExt.Probability.IsotropicConstant

/-- **Sharp convex-body isotropic constant conjecture.** The supremum over all dimensions $n \ge 1$
and all full-dimensional convex bodies $K \subseteq \mathbb{R}^n$ of the isotropic constant
$L_K = (\det \operatorname{Cov}(K) / \operatorname{Vol}_n(K)^2)^{1/(2n)}$ (`bodySupremum`,
in `ENNReal`) equals $1/e$ (`ENNReal.ofReal (Real.exp (-1))`).

Simplices asymptotically attain $1/e$, giving the lower bound $1/e \le \sup_n L_n^{\mathrm{body}}$.
While finiteness (Bourgain's slicing problem) was affirmatively resolved by Klartag and Lehec
(arXiv:2412.15044, Geom. Funct. Anal. 35 (2025), 1147–1168), as of 13 December 2026 *Optimization
Constants in Mathematics* (constant 20b, commit `e43a740f04d2439fee8818e1def909ad3f679ae9`)
records that the sharp value $1/e$ remains open; this `theorem_wanted` target neither proves nor
assumes it.

Source: B. Klartag and J. Lehec, *Affirmative resolution of Bourgain's slicing problem using
Guan's bound*, Geom. Funct. Anal. **35** (2025), 1147–1168, arXiv:2412.15044; D. Davis,
P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026), constant
20b at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/20b.md. -/
public theorem_wanted bodySupremum_eq_inv_exp_one :
    bodySupremum = ENNReal.ofReal (Real.exp (-1))

end MathlibExt.Probability.IsotropicConstantSharpConjectureWanted
