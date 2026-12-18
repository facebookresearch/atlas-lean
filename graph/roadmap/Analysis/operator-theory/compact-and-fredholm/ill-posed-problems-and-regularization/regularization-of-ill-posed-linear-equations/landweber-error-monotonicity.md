# Error monotonicity inequality for Landweber iteration before discrepancy stopping

Let $A \colon X \to Y$ be a [bounded linear operator](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) between real [Hilbert spaces](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) with $\|A\| \le 1$, dense range, and [Hilbert-space adjoint](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md) $A^*$. Let $y^\dagger = A x^\dagger$ and let $y^\delta \in Y$ satisfy $\|y^\delta - y^\dagger\| \le \delta$ for $\delta > 0$. Fix $\tau > 1$, let $x_0^\delta = 0$, $x_{k+1}^\delta = x_k^\delta + A^*(y^\delta - A x_k^\delta)$, $r_k = y^\delta - A x_k^\delta$, and let $k(\delta) = \min\{k \ge 0 : \|r_k\| \le \tau \delta\}$. Then for every integer $1 \le k \le k(\delta) - 1$,

$$
\|x_k^\delta - x^\dagger\|^2 - \|x_{k-1}^\delta - x^\dagger\|^2 \le 2(\delta - \|r_k\|)\|r_{k-1}\| < 0.
$$

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Residual monotonicity and convergence of Landweber iteration](landweber-residual-monotonicity-and-convergence.md)

## Sources

- Bangti Jin, *Computational Inverse Problems*, lecture slides, Chinese University of Hong Kong, autumn 2024, Lecture 6, <https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect6.pdf> (PDF of 3 October 2024, SHA-256 c910343a2482f0a7b7b37b58ee9daa0ff45df2fdb781c4035e128f2e300b4ec8): slides 28–29.
