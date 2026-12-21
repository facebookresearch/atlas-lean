# A local Lipschitz estimate for observation time, starting time, and initial state

Let $U\subseteq\mathbb R\times\mathbb R^n$ be open and let $f:U\to\mathbb R^n$ be continuous and locally Lipschitz in the state, uniformly in time. Write $\phi(t,a,x)$ for the value at time $t$ of the solution of $u'=f(t,u)$ with $u(a)=x$. About any initial point there is a compact cylinder $I\times B\subset U$ on which these solutions are defined for every pair of times in $I$ and starting state in $B$. The map $\phi:I\times I\times B\to\mathbb R^n$ is continuous. More precisely, for $t,s,a,b\in I$ and $x,y\in B$,

$$\|\phi(t,a,x)-\phi(s,b,y)\|\le e^{L|t-a|}\|x-y\| + M|t-s| + M e^{L|t-b|}|a-b|.$$

Here one takes a compact $V\subset U$ containing $I\times\phi(I\times I\times B)$. On $V$, $M$ is the maximum of $\|f\|$, and $L$ is the supremum of $\|f(r,u)-f(r,v)\|/\|u-v\|$ over distinct states at the same time $r$. The estimate is local. It does not assume that the field is Lipschitz in time.

## Depends on

- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the real time derivative of each trajectory is the prescribed field.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the initial and observation times may occur in either order.

## Proof depends on

- [Gronwall inequality in integral form](../gronwall-inequality-integral-form.md): compare first the two solutions started at time $a$ from $x$ and $y$. The state Lipschitz bound gives the factor $e^{L|t-a|}$ by Grönwall, reversing the time variable when necessary.
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): compare next the solutions started from $y$ at $a$ and $b$. At time $b$ their difference is bounded by $M|a-b|$, from integration along the first trajectory. Propagating from $b$ to $t$ gives the term with $e^{L|t-b|}$. Finally, moving the observation time along the single trajectory started at $b$ costs at most $M|t-s|$, with no amplification.

## Expansion

Attach the uniform local existence cylinder for varying starting times and states obtained by shrinking the Picard–Lindelöf cylinder in the proof of Theorem 2.9; a fixed-start estimate for already-defined trajectories alone does not provide it.

## Related topics

- [Continuous dependence on initial data](../../../dependence-on-initial-data/continuous-on-solutions-of-locally-lipsc.md): the base continuity result assumes an autonomous field, a common initial time and a given family of solutions.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=55), author-hosted preliminary version, AMS GSM 140, §2.4, Theorem 2.9 and (2.42)–(2.45), pp. 44–45; its proof uses the local cylinder construction of Theorem 2.2 and the common-start estimate (2.43).
- Pinned Mathlib, [common-start comparison on a time-dependent set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/Gronwall.lean#L208-L225 "dist_le_of_trajectories_ODE_of_mem") and [Picard existence with initial-state Lipschitz dependence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/ExistUnique.lean#L79-L86 "IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith"). Neither states the three-term estimate with independently varying times.
