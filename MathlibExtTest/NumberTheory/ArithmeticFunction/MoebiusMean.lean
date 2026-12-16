/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.MoebiusMean
import Mathlib.Analysis.Asymptotics.Lemmas

open Filter
open scoped Topology ArithmeticFunction.Moebius

example : Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ)) / x) atTop (𝓝 0) :=
  MetaMathlibExt.ElMarraki.isLittleO_mertensSum_id.tendsto_div_nhds_zero
