# Probabilistic completeness of the simplified probabilistic roadmap

Consider a robustly feasible path planning problem $(X_{\mathrm{free}}, x_{\mathrm{init}}, X_{\mathrm{goal}})$
and the simplified probabilistic roadmap algorithm with a fixed connection radius $r > 0$ and $n$ independent
uniform samples. There exist $a > 0$ and $n_0 \in \mathbb{N}$ such that for all $n > n_0$ the probability that the
algorithm fails to return a feasible path connecting $x_{\mathrm{init}}$ to $X_{\mathrm{goal}}$ is at most
$e^{-an}$.

## Depends on

- [Robust feasibility for point goals](../planner-completeness-notions/robustly-feasible.md)
- [Goal regions of positive volume and clearance at the goal](remaining-clauses-of-robust-feasibility-probabilistic-comple.md)
- [Free space and relative openness of the goal region](../robust-feasibility/is-kfproblem.md)
- [Robust feasibility for a goal region](../robust-feasibility/robustly-feasible.md)
- [Uniform sampling from the free space](../robust-feasibility/free-law.md)
- [Independence of the samples](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Straight-line collision tests](../robust-feasibility/oracles-faithful.md)
- [The simplified probabilistic roadmap](../robust-feasibility/sprm-output.md) with the Euclidean distance test at radius $r$
- [sPRM success](../robust-feasibility/sprm-success.md): [reachability of a vertex in the goal region](../robust-feasibility/goal-reached.md)

## Proof depends on

- [A robustly feasible point goal in the region](../robust-feasibility/exists-path-problem.md)
- [Robust feasibility of a point goal and existence of a robust path](../robust-feasibility/robustly-feasible-iff-exists-is-robust-p.md)
- [Positive probability of sampling the goal region](../robust-feasibility/free-law-goal-pos.md)
- [Collision-free segments for sPRM edges](../robust-feasibility/sprm-edges-segment-subset.md)
- [Measurability of the sPRM success event](../robust-feasibility/measurable-set-sprm-success.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Linear lower bound for the exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)

## Sources

- S. Karaman and E. Frazzoli, *Sampling-based algorithms for optimal motion planning*, Int. J. Robotics Res. 30(7) (2011); arXiv:1105.1186, Theorem 15 (after Kavraki, Kolountzakis and Latombe, 1998). <https://arxiv.org/abs/1105.1186>
  Read in arXiv:1105.1186v1 on 23 December 2026: §2.1, Definition 1 and Problem 2 (p. 6);
  §§3.1–3.2, Algorithm 2 (pp. 10–12); §4.1, Definition 14 and Theorem 15 (pp. 16–17).
