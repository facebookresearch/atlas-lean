# First-derivative interpolation inequality on $\mathbb{R}^n$

Let $n \ge 1$, let $1 \le q, r \le \infty$, and let $p$ satisfy

$$
\frac{1}{p} = \frac{1}{2}\left(\frac{1}{r} + \frac{1}{q}\right),
$$

with $1 \le p \le \infty$. Then there exists an absolute constant $c > 0$ such that for every $u$ in the [space](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) $L^q(\mathbb{R}^n)$ and in the [Sobolev space](../sobolev-embedding-theorem/mem-sobolev-wk.md) $W^{2,r}(\mathbb{R}^n)$,

$$
\|D u\|_{L^p(\mathbb{R}^n)} \le c \|D^2 u\|_{L^r(\mathbb{R}^n)}^{1/2} \|u\|_{L^q(\mathbb{R}^n)}^{1/2},
$$

where $\|D u\|_{L^p(\mathbb{R}^n)}$ is the largest $L^p$ norm of a first-order partial derivative of $u$ and $\|D^2 u\|_{L^r(\mathbb{R}^n)}$ the largest $L^r$ norm of a second-order partial derivative of $u$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [One-dimensional first-derivative interpolation inequality](one-dimensional-derivative-interpolation-inequality.md)

## Sources

- [L. Nirenberg, On elliptic partial differential equations, *Ann. Scuola Norm. Sup. Pisa* (3) 13 (1959), 115–162](https://www.numdam.org/item/ASNSP_1959_3_13_2_115_0/), Lecture II, inequality (2.5), p. 129.
