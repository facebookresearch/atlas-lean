# Goal regions, robust optimality and asymptotic optimality for sampling planners

Robust feasibility of a path problem and probabilistic completeness of a random planner, for point goals, are separate
definitions and are not part of this node. This node collects the remaining clauses.

## Expansion

1. **Goal regions.** The linked point/region conversions and goal-ball and positive-measure results supply the geometric ingredients. State the transfer from point goals to goal regions in the conventions of Definitions 1 and 14: feasibility allows termination in the closure of the goal, whereas success in the sampled graph requires a vertex in the goal itself. Specify which goal and endpoint-clearance hypotheses give a reachable positive-measure part of the goal.

2. **Robust optimality.** The weak-clearance and robustly optimal path definitions cover the Karaman–Frazzoli notion, including cost continuity along every sequence of collision-free paths converging in bounded-variation norm. Identify the linked point-problem robust optimum with the infimum in Solovey et al., Definitions 2–3, under their exact positive-clearance and cost hypotheses. Distinguish the path-length setting from the more general monotone, total-variation-bounded cost setting.

3. **Asymptotic optimality.** Definition 24 supplies the almost-sure criterion, not the proofs that particular planners satisfy it. Account for the planner-specific hypotheses and proof steps for sPRM, PRM*, RRG, and RRT*, including the stated nearest-neighbor variants of PRM*, RRG, and RRT*. Separately, the [repaired-radius RRT* result](asymptotic-optimality-of-rrt-with-the-repaired-radius.md) needs the hypotheses and proof steps of Solovey et al., Theorem 1, for its in-probability bound within a factor $1+\varepsilon$ of the robust optimum. This bound is not an almost-sure convergence claim.

## Depends on

- [Feasible path to an open goal region](feasible-path-to-open-goal.md)
- [Weak clearance of a collision-free path](weak-delta-clearance.md)
- [Robustly optimal solution of a path-planning problem](robustly-optimal-path.md)
- [Almost-sure asymptotic optimality of a sampling planner](almost-sure-planner-optimality.md)
- [Point Problem](../../../not-yet-classified/robust-feasibility/point-problem.md)
- [To Region](../../../not-yet-classified/robust-feasibility/to-region.md)
- [Is Goal Rel Open](../../../not-yet-classified/robust-feasibility/is-goal-rel-open.md)
- [Robustly Feasible](../../../not-yet-classified/robust-feasibility/robustly-feasible.md)
- [Robust Optimum](../../../not-yet-classified/robust-feasibility/robust-optimum.md)

## Proof depends on

- [To Region](../../../not-yet-classified/robust-feasibility/to-region-2.md)
- [Exists ball subset goal](../../../not-yet-classified/robust-feasibility/exists-ball-subset-goal.md)
- [Measure goal pos](../../../not-yet-classified/robust-feasibility/measure-goal-pos.md)

## Sources

- Sampling-based Algorithms for Optimal Motion Planning — S. Karaman, E. Frazzoli, Sec. 2.1 (paths and cost assumptions); Sec. 4.1 (strong $\delta$-clearance, robust feasibility, Definition 14, Theorems 15–17); Sec. 4.2 (robustly optimal solutions, Definition 24). <https://people.eecs.berkeley.edu/~pabbeel/cs287-fa15/optreadings/rrtstar.pdf>
- Stanford CS326 (2009) Class #6: Sampling-Based Motion Planning: Probabilistic Roadmaps — J.-C. Latombe, Stanford University CS326 graduate reading list. <http://ai.stanford.edu/~latombe/cs326/2009/class5/class5.htm>
- Revisiting the Asymptotic Optimality of RRT* — K. Solovey, L. Janson, E. Schmerling, E. Frazzoli, M. Pavone, ICRA 2020. <https://par.nsf.gov/servlets/purl/10192531> Sec. II, Definitions 2 and 3 (robust paths, robust optimum); Sec. IV, Theorem 1.
