/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GammaMoments
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Domains.Biology.PopulationGenetics.GammaChiasma

@[expose] public section

namespace WantedExt.Biology.GammaChiasmaWanted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable def obligateSD (v r : ℝ) : ℝ :=
  Real.sqrt (variance (fun ω => (obligateCount 1 ω : ℝ)) (modelMeasure v r))

end WantedExt.Biology.GammaChiasmaWanted
