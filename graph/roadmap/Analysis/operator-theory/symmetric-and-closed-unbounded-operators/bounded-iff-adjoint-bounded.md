# A densely defined operator is bounded exactly when its adjoint is bounded and everywhere defined

Let $\mathcal H$ be a separable complex Hilbert space, the standing setting of the source, with inner product $\langle\cdot,\cdot\rangle$ conjugate-linear in the first argument and linear in the second. Let $\mathcal L(\mathcal H)$ be the space of bounded linear operators defined on all of $\mathcal H$. Let $A\colon D(A)\to\mathcal H$ be a linear map on a dense linear subspace $D(A)\subseteq\mathcal H$, with adjoint $A^*$: its domain $D(A^*)$ is the set of $\psi\in\mathcal H$ for which some $\tilde\psi\in\mathcal H$ satisfies $\langle\psi,A\varphi\rangle=\langle\tilde\psi,\varphi\rangle$ for every $\varphi\in D(A)$, and $A^*\psi=\tilde\psi$. Following the source, a bounded densely defined operator is identified with its unique bounded extension to all of $\mathcal H$.

Then $A\in\mathcal L(\mathcal H)$ if and only if $A^*\in\mathcal L(\mathcal H)$. Explicitly: there is a constant $C\ge0$ with $\|A\psi\|\le C\|\psi\|$ for every $\psi\in D(A)$ if and only if $D(A^*)=\mathcal H$ and $A^*$ is bounded.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Bounded linear operator between normed spaces, and its operator norm](../bounded-operators/bounded-linear-operator.md)
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Riesz representation theorem for Hilbert spaces](../../hilbert-spaces/riesz-representation-hilbert.md)
- [Closedness of the adjoint, and the closure as the double adjoint](adjoint-is-closed-and-closure-is-double-adjoint.md)

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, second edition, Graduate Studies in Mathematics 157, American Mathematical Society (2014), §2.2, Theorem 2.6 and the sentence before it, p. 74, with the convention on bounded operators after (2.14), p. 66, in the [online edition the author posts with the AMS's permission](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf).
