# Permanence of replicator equations by average Lyapunov functions

The replicator equation $\dot x_i = x_i((Ax)_i - x\cdot Ax)$ on $S_n$ is permanent if there is a compact set $K$ in the interior of $S_n$ such that every interior orbit eventually stays in $K$. Hofbauer and Sigmund (2003, Theorem 5) state the criterion: the replicator equation is permanent if there exists $p$ in the interior of $S_n$ with

$$p\cdot Ab > b\cdot Ab$$

for all rest points $b$ on the boundary of $S_n$. Since the rest points on the boundary form a finite union of convex sets, it suffices to check the inequality at their extreme points, which gives a finite system of linear inequalities for $p$. For monocyclic payoff matrices ($a_{ii} = 0$, $a_{ij} > 0$ if $i = j + 1 \bmod n$, $a_{ij} \le 0$ otherwise) the replicator equation is permanent if and only if there is an interior rest point $z$ with $z\cdot Az > 0$ (their Theorem 6).

## Depends on

- [Solution of the replicator equation](is-solution.md)
- [Rest point of the replicator equation](is-rest-point.md)

## Proof depends on

- [Average Lyapunov functions for semiflows on compact spaces](../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/average-lyapunov-functions-for-semiflows.md)
- [Boundary rest points decide the average increase along boundary orbits](average-increase-at-boundary-orbits-from-rest-points.md)
- [A volume obstruction to the permanence of a replicator equation](volume-obstruction-to-permanence.md)
- [Mean payoff at a boundary rest point of a monocyclic game](mean-payoff-at-a-boundary-rest-point-of-a-monocyclic-game.md)
- [Mixed payoff certificates from an interior monocyclic rest point](mixed-payoff-certificates-from-an-interior-monocyclic-rest-point.md)
- [No interior equilibrium means no interior limit points](lotka-volterra-replicator-systems-with-no-interior-equilibrium-have-no.md), for the interior rest point of a permanent equation
- [Uniqueness of replicator solutions](eq-of-initial.md)
- [Continuous dependence on initial data for a `C¹` field](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/continuous-on-solutions-of-cont-diff-on.md), for the flow on the simplex
- [Compact return criterion for extending an ODE solution](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/compact-return-criterion-for-extending-an-ode-solution.md), for solutions in the simplex at all times
- [Derivative of the Lyapunov product along replicator solutions](evolutionarily-stable-strategies/derivative-of-the-lyapunov-product.md)
- [Invariance of the faces of the simplex](eq-zero-of-eq-zero.md)
- [Invariance of the simplex (Hofbauer–Sigmund 1998, §7.1)](mem-simplex.md)

## Sources

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, Sec. 2.5, Theorems 4–6. <https://doi.org/10.1090/S0273-0979-03-00988-1>
