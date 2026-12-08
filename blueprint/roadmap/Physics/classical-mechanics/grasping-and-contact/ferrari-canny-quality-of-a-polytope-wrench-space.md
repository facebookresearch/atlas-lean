# Ferrari–Canny quality of a polytope wrench space

When the friction cones of a grasp are polyhedral, its grasp wrench space is a polytope; if it contains the origin, its Ferrari–Canny quality is the distance from the origin to the nearest facet hyperplane.

Let $\mathcal{W} \in \{\mathcal{W}_{L_1}, \mathcal{W}_{L_\infty}\}$ be a grasp wrench space of a grasp whose friction cones are all polyhedral (linearized), written in facet form as $\mathcal{W} = \{w \in \mathbb{R}^d : a_j^\top w \le b_j,\ j = 1, \dots, F\}$ with $\|a_j\|_{\rho,*} = 1$ and $b_j \ge 0$, where $\|\cdot\|_{\rho,*}$ is the norm dual to the scaled wrench norm of the [Ferrari–Canny grasp quality metric](ferrari-canny-grasp-quality-metric.md), and $Q$ the Ferrari–Canny quality.

**Theorem (Ferrari–Canny).** $Q(\mathcal{W}) = \min_{1 \le j \le F} b_j$, the smallest distance from the origin to a facet hyperplane of $\mathcal{W}$.

**Proof.** The ball $\overline{B}_r^\rho(0)$ lies in the half-space $a_j^\top w \le b_j$ exactly when $r\, \|a_j\|_{\rho,*} \le b_j$, that is $r \le b_j$; it lies in $\mathcal{W}$ exactly when this holds for every $j$.

## Depends on

- [Ferrari–Canny grasp quality metric](ferrari-canny-grasp-quality-metric.md)

## Proof depends on

- [Ferrari–Canny grasp quality metric](ferrari-canny-grasp-quality-metric.md)

## Sources

- C. Ferrari and J. Canny, *Planning Optimal Grasps*, Proceedings of the IEEE International Conference on Robotics and Automation (ICRA), 1992, 2290–2295, [doi:10.1109/robot.1992.219918](https://doi.org/10.1109/robot.1992.219918), p. 2292 (linearized friction cones) and pp. 2293–2294.
