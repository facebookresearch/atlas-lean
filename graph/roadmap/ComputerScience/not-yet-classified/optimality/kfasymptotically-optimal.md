# KFAsymptotically Optimal

KF Definition 24 for a planner graph on the box domain, with i.i.d. samples from the
free-set law read through the raw prefix of size `N`. The planner output may depend on
the cost being optimized, as in the source (parent selection and rewiring compare
costs); a cost-independent planner ignores that argument. For every source problem,
every KF cost and every robustly optimal path (selected root-BV, endpoint-fixed
reading), the graph-walk cost into the goal satisfies the almost-everywhere limsup kernel
with the optimum's cost. The graph cost uses the goal-vertex view, terminal set `P.goal`: a selected
view, stronger than the closure view `closure P.goal` of KF's feasible paths. The closure view
is at most it (`graphBestCost_anti`), so with the geometric lower bound
(`RegionProblem.IsRobustlyOptimal.cost_le_graphBestCost`, whose edge premise the
`*_segment_subset` lemmas give under `Oracles.LinkSound`) it inherits the kernel by
`AlmostSurelyOptimal.of_le`, while a negative result for the goal view does not transfer.
Exact-minimum and probability-one readings need `GraphSourceAgreement` and
`almostSurelyOptimal_iff_measure_eq_one`.
