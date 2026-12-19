# The first sign blocks give an invertible root interpolation matrix

**Lemma (Albouy–Fu, §3, p. 4).** Let $\alpha_0<\cdots<\alpha_n$ be real exponents, and assign a sign from $\{-1,1\}$ to each exponent. Partition the indices into maximal consecutive blocks of equal sign, numbered $0,\ldots,k$ in increasing exponent order. For each block $j$, let $\phi_j(x)$ be the sum of $x^{\alpha_i}$ over the indices $i$ in that block, for $x>0$.

Let $x_1,\ldots,x_r$ be distinct positive numbers with positive integer multiplicities $m_1,\ldots,m_r$, and let $p=m_1+\cdots+m_r$ satisfy $1\le p<k$. Form the $p\times p$ matrix with columns $j=0,\ldots,p-1$ and rows $(s,d)$ for $1\le s\le r$ and $0\le d<m_s$. Its entry in row $(s,d)$ and column $j$ is $\phi_j^{(d)}(x_s)$, with $\phi_j^{(0)}=\phi_j$. This matrix is invertible.

The argument in §3 uses the positive-root bound from §2: a nonzero kernel vector would give a sum of the first $p$ block functions that vanishes to order at least $m_s$ at each $x_s$. After omitting blocks with zero coefficients, the sum has at most $p-1$ sign changes, so it cannot have $p$ positive roots counted with multiplicity.

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md), for the terms in each block function.

## Proof depends on

- [Differentiation after a power shift removes a chosen sign change](power-shift-removes-sign-change.md), for the induction step in the positive-root bound in §2(iii).
- [Number of sign changes of a sign pattern](../sign-changes.md), for bounding the sign changes of the kernel combination by $p-1$.
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md), for interpreting the vanishing derivative conditions as lower bounds on the orders of the roots.

## Sources

- Alain Albouy and Yanning Fu, [*Some remarks about Descartes’ rule of signs*](https://doi.org/10.4171/EM/262), *Elemente der Mathematik* **69** (2014), no. 4, 186–194. Locators in [arXiv:1307.6842v1](https://arxiv.org/abs/1307.6842v1): §3, pp. 3–4 for the block functions and p. 4 for invertibility of the first $p$ columns and the derivative rows; §2(ii)–(iii), pp. 2–3 for the positive-root bound.
