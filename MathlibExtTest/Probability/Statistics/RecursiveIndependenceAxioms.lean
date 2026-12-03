/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.RecursiveIndependence
import MathlibExt.Probability.Statistics.RecursiveIndependenceConsistency
import MathlibExt.Probability.Statistics.RecursiveIndependenceMeans
import MathlibExt.Probability.Statistics.RecursiveIndependenceScores

/-! # Dependency checks for the proved statements of recursive independence testing -/

open MathlibExt.Probability.RecursiveIndependence

#print axioms measurable_block
#print axioms MarginalEdge.relevant
#print axioms marginalEdge_comm
#print axioms not_reachable_route_null
#print axioms exists_searchRun
#print axioms SearchRun.subset
#print axioms SearchRun.cost_le
#print axioms SearchRun.sound
#print axioms SearchRun.closed
#print axioms SearchRun.mem_iff_reachable
#print axioms tendsto_search_error
#print axioms not_indepFun_of_classMean_ne
#print axioms routeScore_le_iff
#print axioms routeScore_valid
#print axioms adaptive_routeScore_valid
#print axioms finalBH_fdr_le
