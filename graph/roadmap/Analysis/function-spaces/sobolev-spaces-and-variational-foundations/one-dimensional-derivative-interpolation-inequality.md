# One-dimensional first-derivative interpolation inequality

Let $I$ be either the real line $\mathbb{R}$ or a half-line, let $1 \le q < \infty$ and $1 < r < \infty$, and let $p$ satisfy

$$
\frac{1}{p} = \frac{1}{2}\left(\frac{1}{r} + \frac{1}{q}\right).
$$

Then there exists an absolute constant $c > 0$ such that for every twice continuously differentiable $u$ on $I$ with $u$ in the [space](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) $L^q(I)$ and $D^2 u \in L^r(I)$,

$$
\|D u\|_{L^p(I)} \le c \|D^2 u\|_{L^r(I)}^{1/2} \|u\|_{L^q(I)}^{1/2},
$$

where $\|D u\|_{L^p(I)}$ and $\|D^2 u\|_{L^r(I)}$ are the $L^p$ and $L^r$ norms of the first and second derivatives of $u$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

None.

## Expansion

- Prove that there is an absolute constant $\bar c > 0$ such that for every bounded interval $J \subseteq I$ of length $\lambda$, $\int_J |Du|^p\,dx \le \bar c^{\,p} \lambda^{1+p-p/r} \bigl(\int_J |D^2 u|^r\,dx\bigr)^{p/r} + \bar c^{\,p} \lambda^{-(1+p-p/r)} \bigl(\int_J |u|^q\,dx\bigr)^{p/q}$ (stated without proof in Nirenberg, 1959, Lecture II, Lemma (2.7), p. 130).
- Prove that for $I=[0,\infty)$ and every $L > 0$, $\int_0^L |Du|^p\,dx \le 2 \bar c^{\,p} \bigl(\int_0^\infty |D^2 u|^r\,dx\bigr)^{p/2r} \bigl(\int_0^\infty |u|^q\,dx\bigr)^{p/2q}$ (Nirenberg, 1959, Lecture II, (2.8), pp. 130–131).

## Sources

- [L. Nirenberg, On elliptic partial differential equations, *Ann. Scuola Norm. Sup. Pisa* (3) 13 (1959), 115–162](https://www.numdam.org/item/ASNSP_1959_3_13_2_115_0/), Lecture II, inequality (2.6), pp. 129–131.
