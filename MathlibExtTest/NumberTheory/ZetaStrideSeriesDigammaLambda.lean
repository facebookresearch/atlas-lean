/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaStrideSeriesDigammaLambda

namespace MetaMathlibExt.ZetaStrideSeriesDigammaLambdaTest

open Filter Topology

example (q t : ℕ) (hq : 0 < q) (ht : 0 < t) (a : ℝ) (ha : -1 ≤ a) (ha' : a < 1) :
    Tendsto (fun N : ℕ => ((∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (2 * ((n : ℝ) + 1) + q) /
          (((n : ℝ) + 1 + a + 1) * ((n : ℝ) + 1 - a - 1 + q)) *
            strideSignedSum q t (n + 1) : ℝ) : ℂ))
      atTop (𝓝 ((∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
          (Complex.digamma (((n : ℂ) + 1 + a + 1 + q) / (2 * q)) -
            Complex.digamma (((n : ℂ) + 1 + a + 1) / (2 * q)))) / (2 * q) +
        (∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
          (Complex.digamma (((n : ℂ) + 1 - a - 1 + 2 * q) / (2 * q)) -
            Complex.digamma (((n : ℂ) + 1 - a - 1 + q) / (2 * q)))) / (2 * q))) :=
  tendsto_strideSignedSum_digamma q t hq ht a ha ha'

example (q t : ℕ) (hq : 0 < q) (ht : 0 < t) (a : ℝ) (ha : -1 ≤ a) (ha' : a < 1) :
    Tendsto (fun N : ℕ => ((∑ n ∈ Finset.range N,
        (2 * ((n : ℝ) + 1) + q) /
          (2 * (((n : ℝ) + 1 + a + 1) * ((n : ℝ) + 1 - a - 1 + q))) *
            (strideAlternatingSum q t (n + 1) + (-1 : ℝ) ^ n * strideSignedSum q t (n + 1)) :
          ℝ) : ℂ))
      atTop (𝓝 ((∑' n : ℕ, 1 / (2 * ((n : ℂ) + 1) - 1) ^ t *
          (Complex.digamma ((2 * ((n : ℂ) + 1) + a + q) / (2 * q)) -
            Complex.digamma ((2 * ((n : ℂ) + 1) + a) / (2 * q)))) / (2 * q) +
        (∑' n : ℕ, 1 / (2 * ((n : ℂ) + 1) - 1) ^ t *
          (Complex.digamma ((2 * ((n : ℂ) + 1) - a - 2 + 2 * q) / (2 * q)) -
            Complex.digamma ((2 * ((n : ℂ) + 1) - a - 2 + q) / (2 * q)))) / (2 * q))) :=
  tendsto_strideSums_digamma_odd q t hq ht a ha ha'

example (q t : ℕ) (hq : 0 < q) (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        (2 * ((n : ℝ) + 1) + q) / (2 * (((n : ℝ) + 1) * ((n : ℝ) + 1 + q))) *
          (strideAlternatingSum q t (n + 1) + (-1 : ℝ) ^ n * strideSignedSum q t (n + 1)))
      atTop (𝓝 (∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) ^ (t + 1))) :=
  tendsto_strideSums_dirichletLambda q t hq ht

example (q t p : ℕ) (hq : 0 < q) (ht : 0 < t) (hp : Even p) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (((n : ℝ) + 1) ^ (p + 1) + ((n : ℝ) + 1 + q) ^ (p + 1)) /
          (((n : ℝ) + 1) * ((n : ℝ) + 1 + q)) ^ (p + 1) * strideSignedSum q t (n + 1))
      atTop (𝓝 (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ (p + t + 1))) :=
  tendsto_strideSignedSum_dirichletEta_add q t p hq ht hp

end MetaMathlibExt.ZetaStrideSeriesDigammaLambdaTest
