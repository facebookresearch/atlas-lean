# Continuity and coercivity of the Chebyshev-weighted Dirichlet form

Let $I = (-1, 1)$, let $\omega(x) = (1 - x^2)^{-1/2}$ be the Chebyshev weight, and let $H^1_{0,\omega}(I)$ be the space of functions $u$ with $u, u' \in L^2_\omega(I)$ and $u(\pm 1) = 0$, as on [Hardy-type inequality for the Chebyshev weight](chebyshev-weight-hardy-inequality.md). Write $\|v\|_\omega = \bigl(\int_{-1}^{1} v^2 \omega \, dx\bigr)^{1/2}$. For $u, v \in H^1_{0,\omega}(I)$ put

$$
a_\omega(u, v) = \int_{-1}^{1} u'(x) \, (v \omega)'(x) \, dx = \int_{-1}^{1} u'(x) \bigl( v'(x) + x \, \omega(x)^2 \, v(x) \bigr) \omega(x) \, dx ,
$$

where the second form uses $\omega'(x) = x \, \omega(x)^3$. For all $u, v \in H^1_{0,\omega}(I)$,

$$
a_\omega(u, v) \le 2 \, \|u'\|_\omega \, \|v'\|_\omega \qquad \text{and} \qquad a_\omega(u, u) \ge \frac{1}{4} \, \|u'\|_\omega^2 .
$$

## Depends on

- [Hardy-type inequality for the Chebyshev weight](chebyshev-weight-hardy-inequality.md)

## Proof depends on

- [Hardy-type inequality for the Chebyshev weight](chebyshev-weight-hardy-inequality.md)

## Sources

- J. Shen and T. Tang, [*Spectral and High-Order Methods with Applications*](https://www.math.purdue.edu/~shen7/sp_intro12/book.pdf), Science Press, Beijing, 2006, Section 3.7, (3.7.9), p. 133, and Lemma 3.7.2 with its proof and (3.7.12), pp. 134–135.
