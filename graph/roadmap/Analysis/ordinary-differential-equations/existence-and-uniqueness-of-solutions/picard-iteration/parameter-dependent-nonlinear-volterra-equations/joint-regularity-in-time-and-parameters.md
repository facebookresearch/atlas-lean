# Joint time and parameter regularity on the guaranteed Volterra interval

Consider the nonlinear Volterra equation under the common-interval hypotheses with $M>0$, and take a compact parameter box $\Lambda$ with nonempty interior. If $k(t,\lambda)$ and $K(t,x,\lambda)$ extend to jointly $C^r$ functions on open neighborhoods of their respective time, state and parameter sets, for an integer $r\ge1$, then the solution is jointly $C^r$ in time and parameters on the interior of its guaranteed box $[-T_0,T_0]\times\Lambda$, where $T_0=\min(T,\delta/M)$. The first time derivative is

$$\partial_t x(t,\lambda)=\partial_t k(t,\lambda)+K(t,x(t,\lambda),\lambda).$$

## Depends on

- [A nonlinear Volterra equation with a time-dependent free term](a-volterra-equation-with-a-time-dependent-free-term.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Parameter derivatives of the Volterra solution with continuous time data](smooth-parameter-dependence-without-time-derivatives.md): the pure parameter derivatives are supplied without differentiating the equation in time.
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): differentiate the Volterra integral at its upper endpoint. The displayed equation gives one continuous time derivative; repeated differentiation uses the chain rule and the previously established lower-order derivatives to give the mixed derivatives.
- [Composition of continuously differentiable maps on sets](../../../../calculus-in-normed-spaces/smooth-maps/composition-on-sets.md): apply composition to $(t,\lambda)\mapsto(t,x(t,\lambda),\lambda)$ in $K$. At order $j$ the time derivative formula and joint regularity of order $j-1$ supply all derivatives involving time; the pure parameter derivatives come from the preceding result.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=282), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §9.4, Corollary 9.17 and proof, p. 272, under the existence and parameter-regularity hypotheses of Theorem 9.16, p. 271.
