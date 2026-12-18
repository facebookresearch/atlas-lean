# The second solution at the singular endpoint of the Laguerre equation

For an integer $k\ge0$ and a spectral parameter $\lambda\in\mathbb C$, consider the confluent hypergeometric equation on $r>0$,

$$
r u^{\prime\prime}+(k+1-r)u^{\prime}+\lambda u=0.
$$

It has an entire solution $P$ with $P(0)=1$. As $r\downarrow0$, every solution independent of $P$ is asymptotic to a nonzero multiple of $\log r$ when $k=0$, and to a nonzero multiple of $r^{-k}$ when $k\ge1$. Thus in the measure $r^k e^{-r}\,dr$ all solutions are square integrable near zero for $k=0$ (limit circle); for $k\ge1$ only multiples of $P$ are square integrable there (limit point). The classification concerns the endpoint zero, not square integrability at infinity.

## Depends on

- [Kummer's confluent hypergeometric function](generalized-hypergeometric-series/confluent-hypergeometric.md): the normalized regular series has upper parameter $-\lambda$ and lower parameter $k+1$. The same coefficient formula defines it for complex $\lambda$; no lower rising factorial vanishes.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the relevant norm integrates the squared modulus against the Laguerre weight, not against unweighted length.

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../../sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md): put $a_0=1$ and $a_{m+1}=(m-\lambda)a_m/((m+1)(m+k+1))$. The series $P(r)=\sum_{m\ge0}a_m r^m$ either terminates or converges normally on every bounded disk: the absolute ratio of successive coefficients is $O(1/m)$. The same bound with polynomial factors in $m$ handles the first two differentiated series. Their coefficients cancel in the equation by the recursion. In particular $P(r)=1+O(r)$ and has no zeros on a sufficiently short interval next to zero.
- [Wronskian](../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): write $p(r)=r^{k+1}e^{-r}$. Multiplying the equation by $r^ke^{-r}$ gives $(pu^{\prime})^{\prime}=-\lambda r^ke^{-r}u$. For any other solution $v$ subtraction gives $[p(Pv^{\prime}-P^{\prime}v)]^{\prime}=0$. On an interval where $P\ne0$, every solution therefore satisfies $(v/P)^{\prime}=C/(pP^2)$. Conversely integrating this formula with $C=1$ gives an independent local solution.
- [Global existence and uniqueness for homogeneous linear ODEs](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): on compact intervals inside $(0,\infty)$ write the equation as a first-order system for $(u,u^{\prime})$, taking real and imaginary parts. Extend the continuous matrix constantly beyond both ends of each interval to apply linear initial-value uniqueness and existence there. This continues the local pair uniquely along the positive axis and implies that a vanishing $C$ gives a multiple of $P$ everywhere.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): fix a small $r_0>0$. The integrand $1/(pP^2)$ is $r^{-k-1}(1+O(r))$. Its integral from $r_0$ to $r$ is $\log r+O(1)$ for $k=0$ and $-r^{-k}/k+o(r^{-k})$ for $k\ge1$ (at $k=1$ the integrated error is only logarithmic). Multiplication by $P(r)\to1$ preserves each leading term. The regular branch is square integrable for every $k$. For $k=0$ the integral of $(\log r)^2$ is finite at zero, while for $k\ge1$ the weighted squared singular branch is asymptotic to a positive constant times $r^{-k}$, whose integral diverges even at $k=1$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=283), AMS Graduate Studies in Mathematics 157 (2014), §10.4. The second-solution asymptotics and endpoint classification are posed as an exercise in Problem 10.10, printed p. 271. The differential equation is (10.62), p. 268, and the regular-series recursion follows (10.67), pp. 268–269. The square-integrability criterion for limit circle is Theorem 9.9, p. 227.
