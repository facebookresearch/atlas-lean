# Trotter product formula for unitary groups

Let $A$ and $B$ be self-adjoint operators on a separable complex Hilbert space $H$. Assume that their sum $C=A+B$ is self-adjoint on $D(C)=D(A)\cap D(B)$. For each real $t$ and each $x\in H$ there is convergence in the norm of $H$:

$$
\lim_{n\to\infty}\bigl(e^{itA/n}e^{itB/n}\bigr)^n x=e^{itC}x.
$$

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Sum of two partial semilinear maps](operator-sum-on-the-common-domain.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md)
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md)
- [On a compact space an equicontinuous family converges uniformly if and only if it converges pointwise](../../../../../Topology/uniform-spaces/pointwise-and-uniform-convergence-of-equicontinuous-families/equicontinuous-family-converges-uniformly-iff-pointwise.md)
- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../../symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md)

## Expansion

- Prove that $X^n-Y^n=\sum_{j=0}^{n-1}X^{n-1-j}(X-Y)Y^{j}$ for bounded operators $X,Y$ on $H$ (Teschl, 2014, §5.3, proof of Theorem 5.11, p. 155).
- Prove that if $T$ and all $T_n$ are bounded linear operators on $H$ and the $T_n$ satisfy $\|T_n\|\le C$ and $T_n\psi\to T\psi$ for $\psi$ in a dense subset, then $T_n\to T$ strongly (Teschl, 2014, §1.6, Lemma 1.14(iii), p. 57).

## Related topics

- [Trotter product formula](../../../../operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/tendsto-trotter-product.md) — norm convergence for exponentials in a normed algebra.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §5.3, Theorem 5.11, (5.28), p. 155; proof, pp. 155–156; §1.2, p. 48 (separability convention).
