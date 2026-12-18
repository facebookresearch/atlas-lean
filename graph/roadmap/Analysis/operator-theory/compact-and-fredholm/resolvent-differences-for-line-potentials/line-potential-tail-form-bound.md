# Absolute cell masses bound the tail form operator

Let $q:\mathbb R\to\mathbb R$ be measurable and integrable on every bounded interval, with respect to Lebesgue measure. Assume that $m_j=\int_j^{j+1}|q(x)|\,dx$ tends to zero as $|j|\to\infty$ through the integers. For each positive integer $N$, let $r_N$ equal $q$ outside $[-N,N]$ and zero inside it, and set $M_N=\sup_{j\in\mathbb Z,\ |j|\ge N}m_j$. Let $H_0=-d^2/dx^2$ on $L^2(\mathbb R,dx)$ with domain $H^2(\mathbb R)$ and form domain $H^1(\mathbb R)$, where $H^k(\mathbb R)$ consists of the square-integrable functions with square-integrable distributional derivatives through order $k$. Put $h_N(u,v)=\int_{\mathbb R}r_N(x)\overline{u(x)}v(x)\,dx$ on the form domain. For every real $\lambda>2$ the bounded representative $C_{h_N}^{H_0}(\lambda)$ exists and satisfies

$$\|C_{h_N}^{H_0}(\lambda)\|\le M_N\xrightarrow[N\to\infty]{}0,$$

where the norm is the operator norm on $L^2(\mathbb R,dx)$.

## Depends on

- [Relative form compactness at a real shift](relative-form-compactness.md)
- [Whole-line potential form from unit-interval masses](whole-line-potential-form-from-unit-interval-masses.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), ISBN 978-1-4704-1704-8, §9.7, Lemma 9.32, p. 250, and Lemma 9.35, (9.123) and the tail estimate in its proof, pp. 251–252.
