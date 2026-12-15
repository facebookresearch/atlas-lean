# First-derivative interpolation inequality on $\mathbb{R}^n$

On $\mathbb{R}^n$, the $L^p$ norm of the first derivatives is controlled by a geometric mean of the $L^r$ norm of the second derivatives and the $L^q$ norm of the function.

Let $n \ge 1$, let $1 \le q, r \le \infty$, and let $p$ satisfy

$$
\frac{1}{p} = \frac{1}{2}\left(\frac{1}{r} + \frac{1}{q}\right),
$$

with $1 \le p \le \infty$. Then there exists an absolute constant $c > 0$ such that for every $u \in W^{2,r}(\mathbb{R}^n) \cap L^q(\mathbb{R}^n)$,

$$
\|D u\|_{L^p(\mathbb{R}^n)} \le c \|D^2 u\|_{L^r(\mathbb{R}^n)}^{1/2} \|u\|_{L^q(\mathbb{R}^n)}^{1/2},
$$

where $\|D u\|_{L^p(\mathbb{R}^n)}$ and $\|D^2 u\|_{L^r(\mathbb{R}^n)}$ are the $L^p$ and $L^r$ norms of the first- and second-order derivatives of $u$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [One-dimensional first-derivative interpolation inequality](one-dimensional-derivative-interpolation-inequality.md)

## Expansion

Prove that (2.5) follows from (2.6) by integrating with respect to the other variables and applying Hölder's inequality ((2.5)).

## Sources

- [L. Nirenberg, On elliptic partial differential equations, *Ann. Scuola Norm. Sup. Pisa* (3) 13 (1959), 115–162](https://www.numdam.org/item/ASNSP_1959_3_13_2_115_0/), Lecture II, inequality (2.5), p. 129.
