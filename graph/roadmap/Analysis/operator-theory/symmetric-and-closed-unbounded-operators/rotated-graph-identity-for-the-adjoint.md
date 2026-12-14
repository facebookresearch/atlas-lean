# Rotated-graph identity for the adjoint, and unitary preservation of orthogonal complements

Let $A$ be a [densely defined operator](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md) on a [separable](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md) complex [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $\mathcal H$. Let $U\colon$ [$\mathcal H^2$](../../hilbert-spaces/hilbert-direct-sum-finite.md) $\to \mathcal H^2$ be the unitary operator $U(\phi, \psi) = (\psi, -\phi)$. For an operator $B$, $\Gamma(B) = \{(\psi, B\psi) \mid \psi \in D(B)\}$ is its graph, and $M^\perp$ is the [orthogonal complement](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md) of a subset $M$.
A bijective linear operator $T$ from a [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $\mathcal H_1$ to a [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $\mathcal H_2$ is called unitary if it preserves scalar products, $\langle Tx, Ty\rangle_2 = \langle x, y\rangle_1$ for $x, y \in \mathcal H_1$.

1. $\Gamma(A^*) = (U\Gamma(A))^\perp$.
2. Let $\mathcal K$ be a [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md), let $W: \mathcal K \to \mathcal K$ be unitary, and let $N \subseteq \mathcal K$. Then $W(N^\perp) = (WN)^\perp$.

## Depends on

- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Orthogonal complement in a Hilbert space](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)

## Proof depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): definition of the adjoint, for item 1.
- [Inner product on a finite ℓ² product of inner product spaces](../../hilbert-spaces/hilbert-direct-sum-finite.md): inner product on $\mathcal H^2$, for item 1.
- Teschl, §1, Problem 1.4 (item 2; stated as an exercise, with no proof given).

## Expansion

Prove that a unitary $W$ satisfies $W(N^\perp) = (WN)^\perp$ (item 2).

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, second edition, Graduate Studies in Mathematics 157, American Mathematical Society (2014), §2.2, proof of Lemma 2.4(i), equation (2.44), p. 74, in the [online edition the author posts with the AMS's permission](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf).
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, second edition, Graduate Studies in Mathematics 157, American Mathematical Society (2014), §1, Problem 1.4, in the [online edition the author posts with the AMS's permission](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf).
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, second edition, Graduate Studies in Mathematics 157, American Mathematical Society (2014), §1.1, equation (1.13), p. 44, in the [online edition the author posts with the AMS's permission](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf).
