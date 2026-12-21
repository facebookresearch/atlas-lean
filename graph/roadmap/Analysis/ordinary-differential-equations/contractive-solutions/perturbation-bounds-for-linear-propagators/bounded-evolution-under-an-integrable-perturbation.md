# An integrable coefficient perturbation preserves bounded evolution from time zero

Let $A,B:[0,\infty)\to\mathbb R^{n\times n}$ be continuous, and write $\Pi_H(t,s)$ for the principal matrix solution of $\dot x=H(t)x$ normalized to the identity at $s$. Suppose $\|\Pi_A(t,s)\|\le C$ for every $t\ge s\ge t_0$, where $C>0$ and $t_0\ge0$, and suppose

$$\int_0^\infty \|B(r)\|\,dr<\infty.$$

Then there is a finite $D>0$ such that $\|\Pi_{A+B}(t,0)\|\le D$ for all $t\ge0$. In particular all solutions from time zero are bounded by $D$ times the norm of their initial state. The integral is the finite improper integral of the nonnegative operator norm. Neither decay to zero nor an asymptotic approximation by the unperturbed solution is asserted.

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Linear Solution Operator](../../dependence-on-initial-data/linear-solution-operator.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Variation of constants for time-varying linear systems](../../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md): apply variation of constants on $[t_0,t]$, where the assumed two-time estimate is available. For $u(t)=\|x(t)\|$ it gives $u(t)\le C u(t_0)+C\int_{t_0}^t\|B(r)\|u(r)\,dr$.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): apply the norm bound with Lebesgue measure restricted to the time interval to pass from the vector integral to the scalar inequality for the solution norm.
- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): call the right-hand side $v(t)$, and put $K(t)=C\int_{t_0}^t\|B(r)\|\,dr$. These integrands are continuous, and $v^{\prime}(t)=K^{\prime}(t)u(t)\le K^{\prime}(t)v(t)$.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): the integrating factor makes $e^{-K(t)}v(t)$ nonincreasing. Thus $u(t)\le C u(t_0)\exp(C\int_{t_0}^{\infty}\|B(r)\|\,dr)$, with no smallness condition on the integral.
- [Fundamental matrix of a linear system](../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): evolution from time zero to any time in $[0,t_0]$ has bounded operator norm by continuity on this compact interval. In particular it bounds $u(t_0)$ by a constant times $u(0)$. Combining the two intervals and taking the supremum over unit initial vectors gives the conclusion.

## Related topics

- [Uniform exponential decay under an eventually bounded coefficient perturbation](exponential-decay-under-a-bounded-tail-perturbation.md): the exponential estimate trades a uniform size bound against a positive decay margin. The integrability hypothesis here controls accumulated growth without any decay margin.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=110), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §3.7, Theorem 3.23, (3.158)–(3.160), pp. 99–100. For $t_0>0$ the proof here applies the variation formula (3.97) starting at $t_0$ with state $x(t_0)$ and uses (3.88) and bounded evolution on the compact initial interval to recover the bound from zero; the printed proof does not make this separation.
