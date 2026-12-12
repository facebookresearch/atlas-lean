# Path covers for a fixed-radius roadmap with a sampled goal

The covering argument for a roadmap follows a path of positive clearance and
asks whether each of a finite sequence of balls contains a sample. For
fixed-radius sPRM the event of interest is connection from the start to a
vertex in the goal region.

## Expansion

Give the geometric step of this covering argument for a fixed connection radius
$r>0$ and a goal region open relative to the free space. Starting with a
positive-clearance path to the *closure* of the goal, specify the first connection from the start, how
consecutive occupied balls give collision-free edges of length at most $r$,
and where a sampled vertex enters the goal itself. Account separately for the
probability that one of the finitely many required balls is missed by the
independent uniform free samples.

## Depends on

- [Robust feasibility for a goal region](../../../not-yet-classified/robust-feasibility/robustly-feasible.md)
- [Goal openness relative to the free space](../../../not-yet-classified/robust-feasibility/is-goal-rel-open.md)
- [Fixed-radius simplified probabilistic roadmap](fixed-radius-sprm.md)
- [Reachability of a vertex in the goal](../../../not-yet-classified/robust-feasibility/goal-reached.md)

## Proof depends on

- [A positive-clearance path reaching a point in the goal](../../../not-yet-classified/robust-feasibility/exists-path-problem.md)
- [An open ball contained in the goal](../../../not-yet-classified/robust-feasibility/exists-ball-subset-goal.md)

## Sources

- S. Karaman and E. Frazzoli, [*Sampling-based algorithms for optimal motion planning*](https://doi.org/10.1177/0278364911406761), *International Journal of Robotics Research* 30(7) (2011), 846–894. [arXiv:1105.1186v1](https://arxiv.org/pdf/1105.1186v1), Definition 1, Algorithm 2 and §4.1, Definition 14 and Theorem 15.
- L. E. Kavraki, M. N. Kolountzakis and J.-C. Latombe, [*Analysis of probabilistic roadmaps for path planning*](https://doi.org/10.1109/70.660866), *IEEE Transactions on Robotics and Automation* 14(1) (1998), 166–171, §II (two-endpoint query), §III, proof of Theorem 1, equations (2)–(3), and §VII (higher dimensions).
