# First-derivative interpolation inequality on $\mathbb{R}^n$

Let $n \ge 1$, let $1 \le q, r \le \infty$, and let $p$ satisfy

$$
\frac{1}{p} = \frac{1}{2}\left(\frac{1}{r} + \frac{1}{q}\right),
$$

with $1 \le p \le \infty$. Then there exists an absolute constant $c > 0$ such that for every $u \in L^q(\mathbb{R}^n)$ in the [Sobolev space](../sobolev-embedding-theorem/mem-sobolev-wk.md) $W^{2,r}(\mathbb{R}^n)$,

$$
\|D u\|_{L^p(\mathbb{R}^n)} \le c \|D^2 u\|_{L^r(\mathbb{R}^n)}^{1/2} \|u\|_{L^q(\mathbb{R}^n)}^{1/2},
$$

where $\|D u\|_{L^p(\mathbb{R}^n)}$ is the largest $L^p$ norm of a first-order partial derivative of $u$ and $\|D^2 u\|_{L^r(\mathbb{R}^n)}$ the largest $L^r$ norm of a second-order partial derivative of $u$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [One-dimensional first-derivative interpolation inequality](one-dimensional-derivative-interpolation-inequality.md)

## Expansion

- Prove that for $q < \infty$ and $1 < r < \infty$ the inequality follows from the [one-dimensional first-derivative interpolation inequality](one-dimensional-derivative-interpolation-inequality.md) by integrating in the other variables and applying Hölder's inequality (stated without proof in Nirenberg, Lecture II, p. 129).
- Prove the inequality in the cases $q = \infty$, $r = 1$ and $r = \infty$ (stated without proof in Nirenberg, Lecture II, p. 129).

## Sources

- [L. Nirenberg, On elliptic partial differential equations, *Ann. Scuola Norm. Sup. Pisa* (3) 13 (1959), 115–162](https://www.numdam.org/item/ASNSP_1959_3_13_2_115_0/), Lecture II, inequality (2.5), p. 129.
