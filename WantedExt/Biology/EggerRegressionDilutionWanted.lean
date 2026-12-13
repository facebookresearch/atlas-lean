/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Probability.IdentDistrib
public import MathlibExt.Probability.Statistics.CochranQ
public import Domains.Biology.StatisticalGenetics.EggerRegressionDilution

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
  (eggerSlope eggerIntercept ivwWeight weightedMean weightedCov)
open MathlibExt.Probability.Statistics.MetaAnalysis (cochranQ)

end WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted
