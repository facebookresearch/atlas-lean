/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.TimeSeries.LocalSimilarity
public import MathlibExt.Probability.TimeSeries.RandomWalkMaximumLimit

/-!
# Half-normal limit for the maximum of an iid walk

This is a limit for a single walk, not a Gaussian inequality for a fixed sample or for the
signed local similarity score. In a lag window the endpoint at prefixes `(i,j)` uses `min i j`
increments: a long observation series can still have short diagonal prefixes. Even uniform
*absolute* CDF error gives no uniform *relative* estimate of a shrinking tail.

The functional limit theorem for polygonal paths is proved in `MathlibExt.Probability.Donsker`
and the Brownian maximum law in
`MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs`.
Identifying the discrete maximum under scaling and passing to uniform CDF
convergence are separate steps.
-/
