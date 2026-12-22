# Bounded iterates with vanishing perturbations track the mean flow

Consider the recursion with continuous field $F:\mathbb R^m\to\mathbb R^m$,
nonnegative steps tending to zero with infinite sum, perturbations $U_i$
and affine interpolation $X$. Suppose the equation $\dot z=F(z)$ has a
unique global integral curve through each initial point, with flow $\Phi$.
Assume

$$
\sup_{n\ge0}\|x_n\|<\infty,\qquad
\lim_{t\to\infty}\Delta(t,T)=0\quad\text{for every }T>0.
$$

Then $X$ is an asymptotic pseudotrajectory of $\Phi$.

## Depends on

- [Affine interpolation and vanishing perturbations on bounded time intervals](affine-interpolation-and-window-perturbations.md)
- [Asymptotic pseudotrajectory of a semiflow](asymptotic-pseudotrajectory.md)
- [Euclidean space $\mathbb{R}^n$](../../../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)
- [Classical solution of a first-order initial value problem](../../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/solution-of-a-first-order-initial-value-problem.md) with $I=\mathbb R$, $t_0=0$ and $f(t,z)=F(z)$.

## Proof depends on

- [Characterization of asymptotic pseudotrajectories by translates of a path](limits-of-translated-paths.md)
- [Derivative of an interval integral at the upper endpoint](../../../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md) for the continuous integrand $F\circ Y$ in the limit of (12), where $Y$ is a limit of translates of $X$.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../../Topology/metric-spaces/heine-borel.md)

## Sources

- Michel Benaïm, [*Dynamics of stochastic approximation algorithms*](https://www.numdam.org/item/SPS_1999__33__1_0.pdf), Séminaire de Probabilités (Strasbourg) 33 (1999), §4.1, Proposition 4.1, pp. 12-14, conditions A1 and A2 (bounded iterates) and the conclusion about the affine interpolation.
