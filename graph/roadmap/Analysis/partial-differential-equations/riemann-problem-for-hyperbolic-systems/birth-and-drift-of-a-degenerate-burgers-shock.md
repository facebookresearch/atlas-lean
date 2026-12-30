# Birth and drift of a degenerate Burgers shock

For the periodic entropy solution of $u_t+(u^2/2)_x=0$, let the initial velocity $f$ be real and smooth with period $L>0$. Suppose $f'$ attains its strictly negative global minimum $-1/T$ at exactly one label $y_0$ modulo $L$. Assume that minimum has finite order $2m$, $m\ge1$. In a real lift write

$$ f(y_0+h)=f_0-h/T+A h^{2m+1}+B h^{2m+2}+O(h^{2m+3}),\qquad A>0,\quad f_0=f(y_0).$$

Let $F$ be a primitive of $f$. There is $\tau_0>0$ such that for $T<t<T+\tau_0$ the solution has exactly one shock per period. Lift its position $X(t)$ near $y_0+Tf_0$, put $\tau=t-T$, and define

$$s=\left(\frac{\tau}{tTA}\right)^{1/(2m)}.$$

The function $y\mapsto F(y)+(X(t)-y)^2/(2t)$ attains its minimum over $\mathbb{R}$ at exactly two labels $y_-<y_+$, both near $y_0$, and

$$ y_\pm=y_0+s\left(\mathord{\pm}1-\frac{(m+1)B}{m(2m+3)A}s+O(s^2)\right).$$

The position and the jump size $J=u(X(t)-,t)-u(X(t)+,t)$ satisfy

$$X(t)=y_0+t f_0+\frac{\tau s^2}{T}\frac{B}{(2m+3)A}+O(\tau s^3),\qquad J(t)=\frac{2s}{t}\big(1+O(s^2)\big).$$

The constants in the $O$-terms depend only on $f$, and the bounds hold for all $t$ in $(T,T+\tau_0)$.

## Depends on

- [Kružkov entropy solution](scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md): the notion of solution used.
- [Lax entropy condition for scalar conservation laws](scalar-conservation-laws-and-entropy-solutions/lax-entropy-condition-for-scalar-shocks.md): the shocks counted are the jumps of that solution, which are Lax-admissible.

## Proof depends on

- [Lax–Oleinik formula for continuous periodic Burgers data](../viscosity-solutions-of-hamilton-jacobi-equations/lax-oleinik-formula-for-periodic-burgers-data.md): the entropy solution is represented, at every $t>0$, by $(x-y(x,t))/t$ off the countable set of ties.
- [A continuous function attains its minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): a margin for $f'$ above its minimum away from $y_0$, and minima of continuous functions on compact sets.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): closed bounded intervals are compact.
- [Fermat's theorem at a local maximum](../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md): a minimizer of the action maximizes its negative, so it is a critical point.
- [Strict second-derivative test, maximum version](../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-strict-local-max-of-deriv-deriv-neg.md): the middle critical point in the fold is a strict local maximum.
- [Intermediate value theorem](../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): preimages under $y\mapsto y+tf(y)$ on monotone branches.
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): derivatives of the action along a branch of critical points.
- [Derivative of a product of functions with values in a normed algebra](../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): the product rule in the same computation.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the difference of two actions as the integral of $\Phi_y$.
- [Taylor expansion from one endpoint of a segment to the other](../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-expansion-with-integral-remainder-along-a/taylor-expansion-from-one-endpoint-of-a-segment.md): the expansion of $f$ at $y_0$ with a smooth remainder.
- [Smoothness of fixed-interval integrals](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/smoothness-of-fixed-interval-integrals.md): smoothness of the integral remainder and of the rescaled area integral over $[0,1]$.
- [Implicit function theorem](../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): the rescaled turning labels and the shift as smooth functions of $s$.

## Expansion

- Check the characteristics, conservation form, jump speed and entropy inequality against [Victor Ivrii, *Partial Differential Equations* (§12.1, (12.1.1)–(12.1.13), pp. 350–354)][ivrii2021pde].

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=360), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1, (12.1.1)–(12.1.3), printed p. 350, for characteristics; (12.1.6)–(12.1.8), printed pp. 351–352, for conservation and jump speed; (12.1.10)–(12.1.13), printed pp. 353–354, for the forward quadratic entropy jump and inequality. The sign check is posed as an exercise in Exercise 12.1.1, printed p. 353.

The main result is derived here.

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=360
