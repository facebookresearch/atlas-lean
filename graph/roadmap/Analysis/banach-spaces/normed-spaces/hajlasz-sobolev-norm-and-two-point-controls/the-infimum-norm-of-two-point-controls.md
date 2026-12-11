# The infimum norm of two-point controls

Let $1<p<\infty$ and let $u\in L^p(\mathbb R^n)$ be real valued, with Lebesgue measure understood. Write $\mathcal D(u)$ for the measurable functions $g:\mathbb R^n\to[0,\infty]$ for which there is a null set $N$ such that

$$
|u(x)-u(y)|\le |x-y|\,[g(x)+g(y)]
\qquad(x,y\in\mathbb R^n\setminus N,\ x\ne y).
$$

Here $|x-y|$ is Euclidean distance. The **same** $N$ works for every pair for the chosen $u$ and $g$. The Hajłasz–Sobolev space $M^{1,p}(\mathbb R^n)$ consists of the $u$ admitting at least one $g\in\mathcal D(u)\cap L^p(\mathbb R^n)$. Its norm is

$$
\|u\|_{M^{1,p}}=\|u\|_{L^p}+\inf_{g\in\mathcal D(u)\cap L^p}\|g\|_{L^p}.
$$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Normed vector space](../normed-space.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.4, Definition 5.39 and (5.40), p. 145](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=148).
