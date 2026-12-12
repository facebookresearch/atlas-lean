# Farber's topological complexity of a configuration space

Farber's unreduced topological complexity $\mathrm{TC}(X)$ of a path-connected configuration space $X$ is the smallest number $k \ge 1$ of open sets covering $X \times X$ on each of which the endpoint fibration $\pi : PX \to X \times X$ admits a continuous motion-planning section.

Let $X$ be a path-connected topological space and let $\pi : PX \to X \times X$, $\pi(\gamma) = (\gamma(0), \gamma(1))$, be the endpoint evaluation fibration on the compact-open path space $PX = C([0, 1], X)$.

1. **Unreduced topological complexity.** The **topological complexity** $\mathrm{TC}(X) \in \mathbb{N}_{\ge 1} \cup \{\infty\}$ (in Farber's unreduced convention) is the minimal positive integer $k$ for which there exists an open cover $U_1, \dots, U_k$ of $X \times X$ and continuous local sections $s_i : U_i \to PX$ satisfying $\pi \circ s_i = \mathrm{id}_{U_i}$ for each $i = 1, \dots, k$ (with $\mathrm{TC}(X) = \infty$ if no finite such cover exists).

2. **Reduced convention.** Some authors use the **reduced topological complexity** $\widetilde{\mathrm{TC}}(X) = \mathrm{TC}(X) - 1 \ge 0$; under the unreduced convention used here, a nonempty path-connected space satisfies $\mathrm{TC}(X) = 1$ precisely when it admits a single global continuous motion planner (equivalently, when $X$ is contractible).

## Depends on

- [Continuous motion planners and contractibility](continuous-motion-planners-and-contractibility.md)

## Proof depends on

- [Continuous motion planners and contractibility](continuous-motion-planners-and-contractibility.md)

## Sources

- M. Farber, *Topological Complexity of Motion Planning*, Discrete & Computational Geometry 29(2) (2003), 211–221, [doi:10.1007/s00454-002-0760-9](https://doi.org/10.1007/s00454-002-0760-9), definition of topological complexity $\mathrm{TC}(X)$.
- M. Farber, *Invitation to Topological Robotics*, Zurich Lectures in Advanced Mathematics, European Mathematical Society, 2008, [doi:10.4171/054](https://doi.org/10.4171/054), topological complexity of motion planning.
