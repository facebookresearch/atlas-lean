# Kinodynamic sampling-based planning completeness and SST

Forward-propagation sampling-based kinodynamic planners (such as kinodynamic RRT and Stable Sparse RRT, SST) achieve probabilistic completeness without a two-point boundary-value solver whenever a $\delta$-clear dynamically feasible trajectory exists, and SST additionally achieves asymptotic $\delta$-near-optimality while maintaining a sparse witness tree.

Consider a Lipschitz-continuous dynamical system $\dot x = f(x, u)$ on a bounded state space $\mathcal{X} \subset \mathbb{R}^n$ with compact measurable control set $\mathcal{U} \subset \mathbb{R}^m$, obstacle-free state set $\mathcal{X}_{\mathrm{free}} \subseteq \mathcal{X}$, start state $x_0 \in \mathcal{X}_{\mathrm{free}}$, and open goal region $\mathcal{X}_{\mathrm{goal}} \subseteq \mathcal{X}_{\mathrm{free}}$. Suppose there exists a dynamically feasible piecewise-constant-control trajectory $\pi^\star : [0, T^\star] \to \mathcal{X}_{\mathrm{free}}$ from $x_0$ to $\mathcal{X}_{\mathrm{goal}}$ with clearance $\delta > 0$ from $\partial \mathcal{X}_{\mathrm{free}}$ and bounded positive cost $c(\pi^\star)$.

**Theorem (Li–Littlefield–Bekris, 2016).** Under positive-measure uniform random sampling of controls $u \in \mathcal{U}$ and random propagation durations $t \in (0, T_{\mathrm{prop}}]$:

1. **Probabilistic completeness without BVP.** Forward-propagation kinodynamic RRT and SST find a dynamically feasible collision-free trajectory from $x_0$ to $\mathcal{X}_{\mathrm{goal}}$ with probability approaching $1$ as the number of iterations $N \to \infty$ (requiring only forward integration of $\dot x = f(x, u)$ and no exact two-point steering solver).

2. **Asymptotic near-optimality of SST.** With selection radius $\delta_{\mathrm{BN}} > 0$ and witness pruning radius $\delta_s > 0$ satisfying $\delta_{\mathrm{BN}} + 2\delta_s < \delta$, the cost of the best path found by SST converges with probability $1$ to within an explicit $O(\delta_{\mathrm{BN}} + \delta_s)$ factor of the optimal $\delta$-clear cost $c(\pi^\star)$ while retaining only a sparse set of witness nodes.

## Expansion

A modular breakdown requires separate pages for:

1. **Lipschitz flow-tube propagation lemma.** Establish the Grönwall flow-tube deviation bound

    $$
    \|x_1(t) - x_2(t)\|_2 \le e^{L_f t}\|x_1(0) - x_2(0)\|_2 + \frac{L_u}{L_f}(e^{L_f t} - 1)\|u_1 - u_2\|_2
    $$

    along forward-integrated piecewise-constant controls to construct a finite chain of positive-measure balls along $\pi^\star$.

2. **Probabilistic completeness of forward-propagation kinodynamic RRT.** Show that the probability of advancing along the ball chain with random controls and random propagation durations is strictly positive per iteration, giving exponential convergence to $1$ as $N \to \infty$.

3. **Witness-set pruning invariant and SST near-optimality.** Prove that retaining the lowest-cost node inside each $\delta_s$-witness ball preserves reachability along a $(\delta_{\mathrm{BN}} + 2\delta_s)$-shrunk tube around $\pi^\star$ and drives the returned cost to within $O(\delta_{\mathrm{BN}} + \delta_s)$ of $c(\pi^\star)$ almost surely (Li–Littlefield–Bekris 2016).

## Depends on

- [Free configuration space](../configuration-spaces-for-motion-planning/c-free.md)
- [Probabilistically complete random planner](../planner-completeness-notions/probabilistically-complete.md)

## Proof depends on

- [Probabilistic completeness of RRT](../sampling-based-motion-planning/probabilistic-completeness-of-rrt.md)
- [Probabilistically complete random planner](../planner-completeness-notions/probabilistically-complete.md)

## Sources

- Y. Li, Z. Littlefield, and K. E. Bekris, *Asymptotically Optimal Sampling-Based Kinodynamic Planning*, International Journal of Robotics Research 35(5) (2016), 528–564, [doi:10.1177/0278364915614386](https://doi.org/10.1177/0278364915614386), probabilistic completeness and asymptotic near-optimality of SST without a BVP solver.
- D. Hsu, R. Kindel, J.-C. Latombe, and S. Rock, *Randomized Kinodynamic Motion Planning with Moving Obstacles*, International Journal of Robotics Research 21(3) (2002), 233–255, [doi:10.1177/027836402320556421](https://doi.org/10.1177/027836402320556421), randomized kinodynamic motion planning.
- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006, [doi:10.1017/CBO9780511546877](https://doi.org/10.1017/CBO9780511546877), Chapter 14 (Sampling-Based Planning Under Differential Constraints).
