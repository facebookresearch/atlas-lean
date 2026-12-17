# Trotter product formula for lower-semibounded operators

On a separable complex Hilbert space $H$, let $C$ be the sum of $A$ and $B$ on $D(A)\cap D(B)$. Assume that each of $A$, $B$ and $C$ is self-adjoint and bounded from below. For every $t\ge0$ and $x\in H$, the following limit holds in $H$-norm:

$$
\lim_{n\to\infty}\bigl(e^{-tA/n}e^{-tB/n}\bigr)^n x=e^{-tC}x.
$$

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Sum of two partial semilinear maps](operator-sum-on-the-common-domain.md)
- [Lower bound for a symmetric Hilbert-space operator](lower-bound-of-a-symmetric-operator.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-integration-against-a-pvm.md)
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../bounded-operators/uniform-boundedness-principle/uniform-boundedness-principle.md)
- [On a compact space an equicontinuous family converges uniformly if and only if it converges pointwise](../../../../../Topology/uniform-spaces/pointwise-and-uniform-convergence-of-equicontinuous-families/equicontinuous-family-converges-uniformly-iff-pointwise.md)

## Expansion

Attach the telescoping estimate on the complete graph-norm domain, the right derivative and norm bounds for the lower-semibounded exponentials, and the passage to all vectors in the argument indicated before Theorem 5.12 (Teschl, §5.3, pp. 155–156).

- Prove that for bounded operators $X, Y$ on $H$ and $n \ge 1$, $X^n - Y^n = \sum_{j=0}^{n-1} X^{n-1-j}(X - Y)Y^j$ (stated without proof in Teschl, 2014, §5.3, proof of Theorem 5.11, p. 155).
- Prove that if $A, B \ge 0$, then for $t > 0$, $n \ge 1$ and $\tau = t/n$, $\bigl\|\bigl((e^{-\tau A}e^{-\tau B})^n - e^{-tC}\bigr)x\bigr\| \le t\,\max_{0 \le s \le t} \tau^{-1}\bigl\|(e^{-\tau A}e^{-\tau B} - e^{-\tau C})e^{-sC}x\bigr\|$ for every $x \in H$ (not covered in Teschl, 2014, §5.3, the sentence before Theorem 5.12 and Problem 5.11, p. 156).
- Prove that for $x \in D(C) = D(A) \cap D(B)$, $\tau^{-1}(e^{-\tau A}e^{-\tau B} - e^{-\tau C})x \to 0$ as $\tau \downarrow 0$ (not covered in Teschl, 2014, §5.3, the sentence before Theorem 5.12 and Problem 5.11, p. 156).
- Prove that there are $C_0$ and $\tau_0 > 0$ with $\tau^{-1}\|(e^{-\tau A}e^{-\tau B} - e^{-\tau C})x\| \le C_0\,\|x\|_{\Gamma(C)}$ for all $x \in D(C)$ and $0 < \tau \le \tau_0$, where $\|x\|_{\Gamma(C)}^2 = \|x\|^2 + \|Cx\|^2$ is the graph norm (not covered in Teschl, 2014, §5.3, the sentence before Theorem 5.12 and Problem 5.11, p. 156).

## Related topics

- [Trotter product formula for unitary groups](trotter-product-for-unitary-groups.md) — the real-time unitary formula.
- [Trotter product formula](../../../../operator-algebras/exponential-limits-and-the-lie-trotter-formula/tendsto-trotter-product.md) — the normed-algebra formula.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §5.3, Theorem 5.12, (5.29), p. 156; §1.2, p. 48 (separability convention).
