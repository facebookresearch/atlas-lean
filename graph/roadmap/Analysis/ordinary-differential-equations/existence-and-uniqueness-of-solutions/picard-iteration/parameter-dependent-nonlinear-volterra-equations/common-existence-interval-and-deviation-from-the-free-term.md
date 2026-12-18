# A common existence interval and deviation estimate for the Volterra solution

In the nonlinear Volterra equation on $I=[-T,T]$ assume $|K(t,u,\lambda)-K(t,v,\lambda)|\le L|u-v|$ for all $u,v\in V$, $t\in I$ and $\lambda\in\Lambda$, with the same $L\ge0$. Choose $\delta>0$ so that the closed ball of radius $\delta$ about every $k(t,\lambda)$ lies in $V$. Set

$$M=\sup_{t\in I,\ \lambda\in\Lambda,\ |v|\le\delta}|K(t,k(t,\lambda)+v,\lambda)|.$$

For $M>0$ put $T_0=\min(T,\delta/M)$. On $[-T_0,T_0]$ each parameter has a unique continuous solution, and $x$ is jointly continuous on $[-T_0,T_0]\times\Lambda$. For all such $t,\lambda$,

$$|x(t,\lambda)-k(t,\lambda)|\le e^{LT_0}\sup_{\eta\in\Lambda}\int_{-T_0}^{T_0}|K(s,k(s,\eta),\eta)|\,ds.$$

The integrand in the estimate uses the known free term rather than the unknown solution.

## Depends on

- [A nonlinear Volterra equation with a time-dependent free term](a-volterra-equation-with-a-time-dependent-free-term.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): write $y=x-k$ and use the norm bound under the oriented integral, reversing it first for negative times. The uniform kernel bound keeps the iteration inside the radius-$\delta$ tube because $M T_0\le\delta$. Compare successive iterates using the uniform state Lipschitz bound as in (2.29).
- [Fixed points of maps whose iterates have null Lipschitz constants](../../../../fixed-point-theory/exists-fixed-point-of-iterate-lipschitz.md): on the closed sup-norm tube for $y=x-k$, successive integrations give the coefficient $(L|t|)^m/m!$ for differences after $m$ iterations, also for $t<0$ by reversing time. Its uniform bound tends to zero. This gives a fixed point for each parameter; two fixed points agree since an iterate has Lipschitz constant less than one.
- [Gronwall inequality in integral form](../../gronwall-inequality/gronwall-inequality-integral-form.md): on either half-interval apply the inequality to $|x-k|$, with constant term bounded by the two-sided integral of the norm of the kernel evaluated at the free term. This verifies the factor $e^{LT_0}$ in (9.54).
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for a fixed shifted curve on the compact time interval, continuity and the uniform tube bound allow passage to the limit in the integral as the parameter varies.
- [Continuous On primitive Icc prod](../../../dependence-on-initial-data/continuous-on-primitive-icc-prod.md): for a fixed time curve in the shifted equation the integral also varies continuously with its endpoint; sup-norm dependence of the fixed curve on the parameter then yields joint continuity.
- [Parameter-dependent fixed points under summable mixed-iterate bounds](uniform-fixed-points-of-mixed-iterates.md)
- [Factorial difference bound for iterates of a Picard operator](picard-iterate-factorial-difference-bound.md)

## Expansion

Verify the application of Theorem 9.12, (9.42)–(9.43), to the shifted Volterra maps $F_\lambda(y)(t)=\int_0^t K(s,k(s,\lambda)+y(s),\lambda)\,ds$ on the common closed tube of continuous curves with $\|y\|_\infty\le\delta$ on $[-T_0,T_0]$. Extend the induction of (2.29) from repeated use of one map to arbitrary parameter choices $\lambda_1,\ldots,\lambda_m$ for every integer $m\ge1$, reversing the integration limits for negative times. The required sup-norm Lipschitz bound for $F_{\lambda_m}\circ\cdots\circ F_{\lambda_1}$ is $(LT_0)^m/m!$. Use its summability together with sup-norm continuity of $\lambda\mapsto F_\lambda(y)$ for each fixed $y$ in the tube to obtain continuity of the fixed curve in the parameter.

## Related topics

- [Picard iterates converge](../picard-iterates-converge.md): the usual ODE formulation iterates from a constant initial state; the present free term need only be continuous in time.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=282), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §9.4, Theorem 9.16, (9.49)–(9.54), pp. 271–272; the referenced Picard estimates are in §2.3, Theorem 2.5, (2.25)–(2.29), pp. 40–41. Compare pinned Mathlib’s [integral Picard existence theorem with a constant initial state](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/PicardLindelof.lean#L722 "IsPicardLindelof.exists_eq_forall_mem_Icc_eq_picard").
