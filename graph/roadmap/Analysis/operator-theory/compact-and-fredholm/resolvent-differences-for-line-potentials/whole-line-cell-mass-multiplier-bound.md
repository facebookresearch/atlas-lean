# Whole-line multiplier estimate from unit-interval masses

Let $q:\mathbb R\to\mathbb R$ be measurable and integrable in absolute value on every bounded interval. With Lebesgue measure $dx$, suppose $M=\sup_{j\in\mathbb Z}\int_j^{j+1}|q(x)|\,dx<\infty$. For every complex-valued $u\in H^1(\mathbb R)=W^{1,2}(\mathbb R)$, with weak derivative $u'$, and every $\varepsilon>0$,

$$
\int_{\mathbb R}|q(x)|\,|u(x)|^2\,dx\le M\left(\varepsilon\|u'\|_2^2+(1+\varepsilon^{-1})\|u\|_2^2\right),
$$

where $\|\cdot\|_2$ is the norm in $L^2(\mathbb R,dx)$. In particular, $|q|^{1/2}u$ belongs to $L^2(\mathbb R,dx)$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Supremum estimate on a translated unit interval](unit-cell-sobolev-supremum-bound.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society (2014), §9.7, Lemma 9.33, (9.121) and the estimate in its proof with the multiplier $|q|^{1/2}$, pp. 250–251.
