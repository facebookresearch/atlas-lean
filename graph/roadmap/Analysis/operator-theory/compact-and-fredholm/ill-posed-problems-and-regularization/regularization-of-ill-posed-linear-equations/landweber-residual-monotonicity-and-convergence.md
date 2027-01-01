# Residual monotonicity and convergence of Landweber iteration

Let $A \colon X \to Y$ be a [bounded linear operator](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) between real [Hilbert spaces](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) with operator norm $\|A\| \le 1$ and [Hilbert-space adjoint](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md) $A^* \colon Y \to X$, and assume that the range of $A$ is dense in $Y$. For any $y^\delta \in Y$, let $x_0^\delta = 0$, $x_{k+1}^\delta = x_k^\delta + A^*(y^\delta - A x_k^\delta)$, and $r_k = y^\delta - A x_k^\delta$ for $k \ge 0$. Then for every $k \ge 1$,

$$
\|r_k\|^2 \le \langle r_{k-1}, r_k \rangle \le \|r_{k-1}\|^2,
$$

both inequalities are strict unless $y^\delta = 0$ or $A A^* y^\delta = y^\delta$, and $\|r_k\| \to 0$ as $k \to \infty$.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md)

## Expansion

- Prove that for a bounded linear operator $A \colon X \to Y$ between real Hilbert spaces with $\|A\| \le 1$, the self-adjoint operator $I - A A^*$ satisfies $\|I - A A^*\| \le 1$ (stated without proof in Jin, 2024, Lecture 6, slide 20, for the powers of $I - A^*A$, applied with $k = 1$ to $A^*$, which satisfies $\|A^*\| = \|A\| \le 1$).
- Prove that for a bounded linear operator $A \colon X \to Y$ between real Hilbert spaces with $\|A\| \le 1$ and dense range, $(I - A A^*)^k y \to 0$ as $k \to \infty$ for every $y \in Y$ (stated without proof in Jin, 2024, Lecture 6, slide 26).

## Sources

- Bangti Jin, *Computational Inverse Problems*, lecture slides, Chinese University of Hong Kong, autumn 2024, Lecture 6, <https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect6.pdf> (PDF of 3 October 2024, SHA-256 c910343a2482f0a7b7b37b58ee9daa0ff45df2fdb781c4035e128f2e300b4ec8): slides 25–27.
