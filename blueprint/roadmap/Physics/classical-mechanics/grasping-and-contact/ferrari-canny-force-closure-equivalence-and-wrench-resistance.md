# Ferrari–Canny force-closure equivalence and wrench resistance

A grasp achieves force closure if and only if its Ferrari–Canny quality is strictly positive ($Q(\mathcal{W}_{L_1}) > 0$, equivalently $Q(\mathcal{W}_{L_\infty}) > 0$), with $Q_{L_1} \le Q_{L_\infty} \le k\, Q_{L_1}$; moreover, $Q(\mathcal{W})$ equals the minimum support-function distance from the origin to the boundary of $\mathcal{W}$.

Let $\mathcal{W}_{L_1}$ and $\mathcal{W}_{L_\infty}$ be the compact convex $L_1$- and $L_\infty$-bounded grasp wrench spaces of a $k$-contact grasp ($k \ge 1$) in $\mathbb{R}^d$ ($d \in \{3, 6\}$) equipped with the scaled Euclidean norm $\|\cdot\|_\rho$ and dual unit sphere $S_\rho^{d-1} = \{u \in \mathbb{R}^d : \|u\|_{\rho,*} = 1\}$.

1. **Nested norm bounds.** The two grasp wrench spaces satisfy $\mathcal{W}_{L_1} \subseteq \mathcal{W}_{L_\infty}$ and $\mathcal{W}_{L_\infty} \subseteq k\,\mathcal{W}_{L_1}$, and consequently

    $$
    Q(\mathcal{W}_{L_1}) \le Q(\mathcal{W}_{L_\infty}) \le k\, Q(\mathcal{W}_{L_1}).
    $$

2. **Force-closure equivalence.** The grasp achieves force closure if and only if $Q(\mathcal{W}_{L_1}) > 0$, if and only if $Q(\mathcal{W}_{L_\infty}) > 0$.
3. **Support-function / facet-distance duality.** For any compact convex set $\mathcal{W} \subset \mathbb{R}^d$ containing $0$,

    $$
    Q(\mathcal{W}) = \min_{u \in S_\rho^{d-1}} h_{\mathcal{W}}(u), \qquad h_{\mathcal{W}}(u) = \max_{w \in \mathcal{W}} u^\top w.
    $$

    In particular, when $\mathcal{W}$ is a polytope $\{w \in \mathbb{R}^d : a_j^\top w \le b_j,\, j = 1, \dots, F\}$ with $\|a_j\|_{\rho,*} = 1$ and $b_j \ge 0$, $Q(\mathcal{W}) = \min_{1 \le j \le F} b_j$ is the minimum signed distance from the origin to any facet hyperplane.

**Proof.** Every vector $f_c \in \mathcal{FC}$ with $\sum_{i=1}^k f_{n,i} \le 1$ satisfies $\max_i f_{n,i} \le 1$, giving $\mathcal{W}_{L_1} \subseteq \mathcal{W}_{L_\infty}$; conversely, $\max_i f_{n,i} \le 1$ implies $\sum_{i=1}^k f_{n,i} \le k$, so scaling by $1/k$ puts $G(f_c/k) \in \mathcal{W}_{L_1}$, proving $\mathcal{W}_{L_\infty} \subseteq k\,\mathcal{W}_{L_1}$ and part 1. Hence $0 \in \operatorname{int}(\mathcal{W}_{L_1})$ iff $0 \in \operatorname{int}(\mathcal{W}_{L_\infty})$, which together with the force-closure theorem yields part 2. For part 3, by Hahn–Banach separation for compact convex sets, $\overline{B}_r^\rho(0) \subseteq \mathcal{W}$ holds iff for every $u \in S_\rho^{d-1}$ the support function of $\overline{B}_r^\rho(0)$ (namely $r$) satisfies $r \le h_{\mathcal{W}}(u)$, i.e., $r \le \min_{u \in S_\rho^{d-1}} h_{\mathcal{W}}(u)$. Taking the supremum over $r \ge 0$ gives part 3, and for a polytope the minimum over $S_\rho^{d-1}$ is attained at an outward unit facet normal $a_j$.

## Depends on

- [Ferrari–Canny grasp quality metric](ferrari-canny-grasp-quality-metric.md)
- [Grasp wrench space and force-closure characterization](grasp-wrench-space-and-force-closure-characterization.md)

## Proof depends on

- [Ferrari–Canny grasp quality metric](ferrari-canny-grasp-quality-metric.md)
- [Grasp wrench space and force-closure characterization](grasp-wrench-space-and-force-closure-characterization.md)
- [Strict separation of a point from a closed convex set](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)

## Sources

- C. Ferrari and J. Canny, *Planning Optimal Grasps*, Proceedings of the IEEE International Conference on Robotics and Automation (ICRA), 1992, 2290–2295, [doi:10.1109/robot.1992.219918](https://doi.org/10.1109/robot.1992.219918), metric bounds and facet-distance computation.
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 5, Section 5.3.2, Constructive force-closure conditions, pp. 224–229.
