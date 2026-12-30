# Discrete hyperbolicity preservation

Let $T:\mathbb R[x]\to\mathbb R[x]$ be a linear finite difference operator of the form $T(p)(x)=\sum_{j=0}^k q_j(x)p(x-j)$, with $k\ge 0$ an integer and $q_j\in\mathbb R[x]$.

For a nonzero real-rooted polynomial $p$ of degree $n$, list the roots with multiplicity as $r_1\le\cdots\le r_n$. Use the convention

$$
\operatorname{mesh}(p)=
\begin{cases}
+\infty & n\le 1,\\
\min_{1\le i<n}(r_{i+1}-r_i) & n\ge 2.
\end{cases}
$$

A repeated root gives mesh zero. Real-rootedness refers to all complex roots, not just the roots found in $\mathbb R$.

Call $T$ a **discrete hyperbolicity preserver** if for every nonzero real-rooted $p$ with $\operatorname{mesh}(p)\ge 1$, either $T(p)=0$ or $T(p)$ is real-rooted with $\operatorname{mesh}(T(p))\ge 1$. No sign condition is imposed on the roots of $p$. The zero output is allowed separately, without assigning a mesh to the zero polynomial.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Substitution of one univariate polynomial into another](../../../polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md)
- [Real-rooted polynomials](../../../zeros-of-polynomials/real-rooted-polynomials/is-real-rooted.md): view the real coefficients as complex numbers.

## Sources

- O. Katkova, M. Tyaglov and A. Vishnyakova, *Hermite-Poulain theorems for linear finite difference operators*, *Constr. Approx.* **52** (2020), 357–393, [arXiv:1901.06398v1](https://arxiv.org/pdf/1901.06398v1#page=4), §1, Definition 1.8, p. 4, for mesh, multiplicities and low degrees.
- P. Lakatos, [Zbl 1353.26012](https://zbmath.org/6629328), review of Brändén, Krasikov and Shapiro, paragraphs 1–2 (not read; unverified), for the class with mesh at least one and the preservation condition.
- Brändén, Krasikov and Shapiro, [arXiv:1204.2963v2](https://arxiv.org/pdf/1204.2963v2), §1, p. 1 for mesh, p. 2 for (1), Definition 1 and Theorem 2. The definition on this page allows the zero output separately.
- P. Brändén, I. Krasikov and B. Shapiro, [*Elements of Pólya-Schur theory in the finite difference setting*](https://doi.org/10.1090/proc/13115), *Proc. Amer. Math. Soc.* **144** (2016), no. 11, 4831–4843 (not read; unverified).
