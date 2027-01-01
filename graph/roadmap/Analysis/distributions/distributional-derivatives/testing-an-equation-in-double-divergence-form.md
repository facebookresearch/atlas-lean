# Testing an equation in double-divergence form

Let $d\in\mathbb N$ and let $\Omega\subseteq\mathbb R^d$ be open. Consider the real scalar equation, for real functions $a_{jk},b_j,c,f,u$ on $\mathbb R^d$,

$$\sum_{j,k=1}^d\partial_j\partial_k(a_{jk}u)+\sum_{j=1}^d\partial_j(b_ju)+cu=f.$$

For $u$ continuous on $\Omega$, take coefficients measurable on $\Omega$ for which $a_{jk}u$, $b_ju$, $cu$ and $f$ are locally integrable on $\Omega$. Its interior weak formulation is the identity

$$\int_\Omega u\left(\sum_{j,k=1}^d a_{jk}\,\partial_j\partial_k\varphi-\sum_{j=1}^d b_j\,\partial_j\varphi+c\varphi\right)dx=\int_\Omega f\varphi\,dx$$

for every real $\varphi\in C_c^2(\Omega)$. Both integrands are integrable on $\Omega$. If all coefficients, $f$ and $u$ are smooth on $\Omega$, the identity for all these tests is equivalent to the pointwise equation on $\Omega$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*, APM346](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=356), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.4.1, worked Example 11.4.1, part 1, (11.4.1)–(11.4.2), p. 346. Example 11.4.1 does not specify minimal integrability hypotheses. The local integrability of the products and the right-hand side is imposed here to make each pairing finite; see [§11.1, Remark 11.1.2(c), (11.1.5), p. 332](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=342) for pairing a locally integrable function with a test.
