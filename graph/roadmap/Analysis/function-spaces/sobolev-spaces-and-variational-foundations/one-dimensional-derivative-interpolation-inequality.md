# One-dimensional first-derivative interpolation inequality

On the full line or a half-line, the $L^p$ norm of the first derivative is controlled by a geometric mean of the $L^r$ norm of the second derivative and the $L^q$ norm of the function.

Let $I$ be either the real line $\mathbb{R}$ or a half-line, let $1 \le q, r \le \infty$, and let $p$ satisfy

$$
\frac{1}{p} = \frac{1}{2}\left(\frac{1}{r} + \frac{1}{q}\right),
$$

with $1 \le p \le \infty$. Then there exists an absolute constant $c > 0$ such that for every $u \in W^{2,r}(I) \cap L^q(I)$,

$$
\|D u\|_{L^p(I)} \le c \|D^2 u\|_{L^r(I)}^{1/2} \|u\|_{L^q(I)}^{1/2},
$$

where $\|D u\|_{L^p(I)}$ and $\|D^2 u\|_{L^r(I)}$ are the $L^p$ and $L^r$ norms of the first and second derivatives of $u$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

None.

## Expansion

Prove that the interpolation estimate on a bounded interval holds (left as an exercise in Nirenberg, Lecture II).

## Sources

- [L. Nirenberg, On elliptic partial differential equations, *Ann. Scuola Norm. Sup. Pisa* (3) 13 (1959), 115–162](https://www.numdam.org/item/ASNSP_1959_3_13_2_115_0/), Lecture II, inequality (2.6), pp. 130–131.
