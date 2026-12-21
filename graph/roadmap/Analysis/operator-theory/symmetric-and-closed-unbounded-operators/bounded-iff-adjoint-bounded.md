# A densely defined operator is bounded exactly when its adjoint is bounded and everywhere defined

Let $A$ be a densely defined operator on a separable complex Hilbert space $\mathcal H$. Write $\mathcal L(\mathcal H)$ for the bounded operators defined on all of $\mathcal H$; in testing membership, identify a bounded densely defined operator with its continuous extension to $\mathcal H$. Then $A\in\mathcal L(\mathcal H)$ if and only if $A^*\in\mathcal L(\mathcal H)$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Bounded linear operator between normed spaces, and its operator norm](../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Adjoint of a bounded operator between Hilbert spaces](../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): boundedness of the adjoint of an everywhere-defined bounded operator.
- [Closedness of the adjoint, and the closure as the double adjoint](adjoint-is-closed-and-closure-is-double-adjoint.md)
- [Linear map](../../../Algebra/modules/linear-map.md)

## Expansion

Attach the bounded-operator representation of a bounded sesquilinear form used in Teschl, Corollary 1.9, in the proof of Theorem 2.6.

- Prove that if $s$ is a sesquilinear form (conjugate linear in its first argument and [linear](../../../Algebra/modules/linear-map.md) in its second, as the inner product) on a [separable](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md) complex [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $\mathcal H$ with $|s(\psi, \varphi)| \le C\|\psi\|\,\|\varphi\|$ for all $\psi, \varphi \in \mathcal H$, then there is a unique [bounded operator](../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) $A \in \mathcal L(\mathcal H)$ with $s(\psi, \varphi) = \langle A\psi, \varphi \rangle$ for all $\psi, \varphi$, and $\|A\| = \sup_{\|\psi\| = \|\varphi\| = 1} |\langle A\psi, \varphi \rangle| \le C$ (stated without proof in Teschl, 2014, §1.3, Corollary 1.9, equations (1.31)–(1.33), pp. 50–51).

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed. (AMS, 2014), [§2.2, Theorem 2.6 and the preceding paragraph, p. 74](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=86) (adjoint boundedness); [§2.2, convention following (2.14), p. 66](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=78) and [§0.5, Theorem 0.29, p. 28](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=40) (identification with the continuous extension); [§1.3, Corollary 1.9, pp. 50–51, and Problem 1.9, p. 51](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=62) (form representation used on p. 74; its proof is assigned as a problem).
- Version read: G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., online edition posted with the permission of the AMS (PDF of 13 March 2018), SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917.
