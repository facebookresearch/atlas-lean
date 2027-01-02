# Goal regions, robust optimality and asymptotic optimality for sampling planners

Robust feasibility of a path problem and probabilistic completeness of a random planner, for point goals, are separate
definitions and are not part of this node. This node collects the remaining clauses.

## Expansion

1. **Goal regions.** The pages below use an open-goal instance $(F,x_0,G)$. Let $d\ge2$ be an integer and $U\subseteq(0,1)^d$ Euclidean-open, set $F=\overline U$ with closure taken in $\mathbb R^d$, and take a start $x_0\in F$ and a goal region $G\subseteq F$ that is open in the subspace topology of $F$, as in [Is KFProblem](../robust-feasibility/is-kfproblem.md). Feasible paths are those of [Is Feasible Path](../robust-feasibility/is-feasible-path.md). The linked point/region conversions and goal-ball and positive-measure results supply the geometric ingredients. State the transfer from point goals to goal regions in the conventions of Definitions 1 and 14: feasibility allows termination in the closure of the goal, whereas success in the sampled graph requires a vertex in the goal itself. Specify which goal and endpoint-clearance hypotheses give a reachable positive-measure part of the goal.

2. **Robust optimality.** The weak-clearance and robustly optimal path definitions cover the Karaman–Frazzoli notion, including cost continuity along every sequence of collision-free paths converging in bounded-variation norm. In the [weak clearance](weak-delta-clearance.md) used here the homotopy is continuous in the bounded-variation norm at every parameter; [Weak Clearance](../optimality/weak-clearance.md) asks only that its slices converge to the path at parameter $0$. Identify the linked point-problem robust optimum with the infimum in Solovey et al., Definitions 2–3, under their exact positive-clearance and cost hypotheses. Distinguish the path-length setting from the more general monotone, total-variation-bounded cost setting.

3. **Asymptotic optimality.** Definition 24 supplies the almost-sure criterion, not the proofs that particular planners satisfy it. [The version here](almost-sure-planner-optimality.md) lets a walk end in the closure of the goal, whereas [KFAsymptotically Optimal](../optimality/kfasymptotically-optimal.md) counts only walks that end in the goal itself. If the start is an interior point of $F$ on the boundary of the goal, the graph whose only vertex is the start has cost $0$ in the first version and $\infty$ in the second. Account for the planner-specific hypotheses and proof steps for sPRM, PRM*, RRG, and RRT*, including the stated nearest-neighbor variants of PRM*, RRG, and RRT*. Separately, the [repaired-radius RRT* result](rrt-star-fixed-stretch-optimality.md) needs the hypotheses and proof steps of Solovey et al., Theorem 1, for its in-probability bound within a factor $1+\varepsilon$ of the robust optimum. This bound is not an almost-sure convergence claim.

## Depends on

- [Is Feasible Path](../robust-feasibility/is-feasible-path.md)
- [Is KFProblem](../robust-feasibility/is-kfproblem.md)
- [Weak clearance of a collision-free path](weak-delta-clearance.md)
- [Robustly optimal solution of a path-planning problem](robustly-optimal-path.md)
- [Almost-sure asymptotic optimality of a sampling planner](almost-sure-planner-optimality.md)
- [Point Problem](../robust-feasibility/point-problem.md)
- [To Region](../robust-feasibility/to-region.md)
- [Is Goal Rel Open](../robust-feasibility/is-goal-rel-open.md)
- [Robustly Feasible](../robust-feasibility/robustly-feasible.md)
- [Robust Optimum](../robust-feasibility/robust-optimum.md)
- [Weak Clearance](../optimality/weak-clearance.md)
- [KFAsymptotically Optimal](../optimality/kfasymptotically-optimal.md)

## Proof depends on

- [To Region](../robust-feasibility/to-region-2.md)
- [Exists ball subset goal](../robust-feasibility/exists-ball-subset-goal.md)
- [Measure goal pos](../robust-feasibility/measure-goal-pos.md)

## Sources

- Sampling-based Algorithms for Optimal Motion Planning — S. Karaman, E. Frazzoli, Sec. 2.1 (paths and cost assumptions); Sec. 4.1 (strong $\delta$-clearance, robust feasibility, Definition 14, Theorems 15–17); Sec. 4.2 (robustly optimal solutions, Definition 24). <https://people.eecs.berkeley.edu/~pabbeel/cs287-fa15/optreadings/rrtstar.pdf>
- Stanford CS326 (2009) Class #6: Sampling-Based Motion Planning: Probabilistic Roadmaps — J.-C. Latombe, Stanford University CS326 graduate reading list. <http://ai.stanford.edu/~latombe/cs326/2009/class5/class5.htm>
- Revisiting the Asymptotic Optimality of RRT* — K. Solovey, L. Janson, E. Schmerling, E. Frazzoli, M. Pavone, ICRA 2020. <https://par.nsf.gov/servlets/purl/10192531> Sec. II, Definitions 2 and 3 (robust paths, robust optimum); Sec. IV, Theorem 1.
