# Strong limits for tests with a common limit at infinity

Let $A$ be self-adjoint on a complex Hilbert space $H$, and for each positive integer $n$ let $A_n$ be self-adjoint on a closed subspace $H_n\subseteq H$ with orthogonal projection $Q_n$ onto $H_n$. Suppose $A_n$ converges to $A$ in the strong resolvent sense on these subspaces. Let $K$ be the closure in $\mathbb R$ of $\sigma(A)\cup\bigcup_{n\ge 1}\sigma(A_n)$. Let $g:K\to\mathbb C$ be bounded and continuous, with a finite limit $c$ as $|t|\to\infty$ through $K$: for every $\varepsilon>0$, $|g(t)-c|<\varepsilon$ for all sufficiently large $|t|$ in $K$. For every $x\in H$,

$$\lim_{n\to\infty}\|g(A_n)Q_nx-g(A)x\|=0.$$

The bounded spectral calculus uses the restriction of $g$ to each operator’s spectrum, and the values of $g(A_n)Q_n$ are viewed in $H$.

## Depends on

- [Strong resolvent convergence on subspaces](strong-resolvent-convergence-on-subspaces.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Uniform approximation by resolvent polynomials](uniform-resolvent-approximation.md)
- [Norm bounds and dense-set tests for strong and weak operator convergence](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/strong-and-weak-limits-of-bounded-operators.md)
- [Strong and weak limits of products of bounded operators](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/limits-of-products-of-bounded-operators.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), §6.6, proof of Theorem 6.31, p. 179, resolvent algebra and uniform closure step; §3.1, Theorem 3.1, pp. 102–103.
