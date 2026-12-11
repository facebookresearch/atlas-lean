# A common existence interval and deviation estimate for the Volterra solution

In the nonlinear Volterra equation on $I=[-T,T]$ assume $K$ is Lipschitz in the state with constant $L\ge0$ independent of time and parameter. Choose $\delta>0$ so that the closed ball of radius $\delta$ about every $k(t,\lambda)$ lies in $V$. Set

$$M=\sup_{t\in I,\ \lambda\in\Lambda,\ |v|\le\delta}|K(t,k(t,\lambda)+v,\lambda)|.$$

For $M>0$ put $T_0=\min(T,\delta/M)$. On $[-T_0,T_0]$ each parameter has a unique continuous solution, and $x$ is jointly continuous on $[-T_0,T_0]\times\Lambda$. For all such $t,\lambda$,

$$|x(t,\lambda)-k(t,\lambda)|\le e^{LT_0}\sup_{\eta\in\Lambda}\int_{-T_0}^{T_0}|K(s,k(s,\eta),\eta)|\,ds.$$

The integrand in the estimate uses the known free term rather than the unknown solution.

## Depends on

- [A nonlinear Volterra equation with a time-dependent free term](a-volterra-equation-with-a-time-dependent-free-term.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): write $y=x-k$ and use the norm bound under the oriented integral, reversing it first for negative times. The uniform kernel bound keeps the iteration inside the radius-$\delta$ tube because $M T_0\le\delta$. Compare successive iterates using the uniform state Lipschitz bound as in (2.29).
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for a fixed shifted curve on the compact time interval, continuity and the uniform tube bound allow passage to the limit in the integral as the parameter varies.
- [Continuous On primitive Icc prod](../../dependence-on-initial-data/continuous-on-primitive-icc-prod.md): for a fixed time curve in the shifted equation the integral also varies continuously with its endpoint; sup-norm dependence of the fixed curve on the parameter then yields joint continuity.

## Expansion

Attach the factorial iterated contraction estimate for the shifted equation on the common tube and its parameter-dependent fixed-point conclusion (Theorems 2.5 and 9.12), which give uniqueness, continuity and the exponential deviation bound.

## Related topics

- [Picard iterates converge](../picard-iterates-converge.md): the usual ODE formulation iterates from a constant initial state; the present free term need only be continuous in time.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=282), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §9.4, Theorem 9.16, (9.49)–(9.54), pp. 271–272; the referenced Picard estimates are in §2.3, Theorem 2.5, (2.25)–(2.29), pp. 40–41. Compare pinned Mathlib’s [integral Picard existence theorem with a constant initial state](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/PicardLindelof.lean#L722 "IsPicardLindelof.exists_eq_forall_mem_Icc_eq_picard").
