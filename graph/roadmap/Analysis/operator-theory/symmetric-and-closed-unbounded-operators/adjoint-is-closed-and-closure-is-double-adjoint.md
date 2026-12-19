# Closedness of the adjoint, and the closure as the double adjoint

Let $A$ be a densely defined operator on a separable complex Hilbert space $\mathcal H$, with adjoint $A^*$. When $D(A^*)$ is dense, write $A^{**}$ for its adjoint.

1. The adjoint $A^*$ is closed.
2. $A$ is closable if and only if $D(A^*)$ is dense in $\mathcal H$. In this case $\overline A=A^{**}$ and $(\overline A)^*=A^*$, where $\overline A$ is the closure of $A$.

## Depends on

- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Closable operator and its closure](closable-operator-and-closure.md)

## Proof depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Orthogonal complement in a Hilbert space](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)

## Expansion

Attach the adjoint-graph identity and the closedness, double-complement and unitary-transport facts about orthogonal complements used in Teschl, §2.2, proof of Lemma 2.4(i)–(ii).

- Prove that for every subset $M$ of a [separable](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md) complex [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $\mathcal H$ the [orthogonal complement](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md) $M^\perp = \{\psi \in \mathcal H : \langle \varphi, \psi \rangle = 0 \text{ for all } \varphi \in M\}$ is a closed linear subspace (Teschl, 2014, §1.3, p. 49).
- Prove that every closed linear subspace $M$ of a separable complex Hilbert space satisfies $M^{\perp\perp} = M$ (Teschl, 2014, §1.3, after (1.29), p. 50).
- Prove that every subset $M$ of a separable complex Hilbert space satisfies $M^{\perp\perp} = \overline{\operatorname{span}(M)}$ (stated without proof in Teschl, 2014, §1.3, equation (1.30), p. 50).
- Prove that for a densely defined operator $A$ on a separable complex Hilbert space $\mathcal H$, with the unitary operator $U(\varphi, \psi) = (\psi, -\varphi)$ on [$\mathcal H \oplus \mathcal H$](../../hilbert-spaces/hilbert-direct-sum-finite.md), the graph of the [adjoint](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md) satisfies $\Gamma(A^*) = (U\Gamma(A))^\perp$ (Teschl, 2014, §2.2, proof of Lemma 2.4(i), equation (2.44), p. 74).
- Prove that for a densely defined operator $A$ on $\mathcal H$, with $U$ as in the previous step, $\overline{\Gamma(A)} = (U^{-1}\Gamma(A^*))^\perp = \{(\psi, \tilde\psi) : \langle \psi, A^*\varphi \rangle - \langle \tilde\psi, \varphi \rangle = 0 \text{ for all } \varphi \in D(A^*)\}$ (Teschl, 2014, §2.2, proof of Lemma 2.4(ii), equation (2.45), p. 74).

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed. (AMS, 2014), [§2.2, Lemma 2.4(i)–(ii), p. 73, and its proof, (2.44)–(2.45), p. 74](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=85). For the unitary transport of orthogonal complements used in the proof, see [§1.3, Problem 1.4, p. 51](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=63).
- Version read: G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., online edition posted with the permission of the AMS (PDF of 13 March 2018), SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917.
