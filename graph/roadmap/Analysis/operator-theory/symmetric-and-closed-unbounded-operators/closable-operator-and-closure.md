# Closable operator and its closure

Let $A$ be a linear operator on a subspace of a separable complex Hilbert space $\mathcal H$. Its domain need not be dense. Write $\Gamma(A)$ for its graph in $\mathcal H\oplus\mathcal H$.

- $A$ is *closable* if for every sequence $(\psi_n)$ in $D(A)$ with $\psi_n\to0$ and $A\psi_n\to\tilde\psi$ in $\mathcal H$, one has $\tilde\psi=0$.
- If $A$ is closable, the closure of $\Gamma(A)$ in $\mathcal H\oplus\mathcal H$ is the graph of exactly one operator $\overline A$, the *closure* of $A$. Thus $D(\overline A)$ consists of the $\psi\in\mathcal H$ for which there is a sequence $(\psi_n)$ in $D(A)$ with $\psi_n\to\psi$ and $(A\psi_n)$ convergent, and then $\overline A\psi=\lim_n A\psi_n$.

## Depends on

- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../hilbert-spaces/orthonormal-bases/hilbert-direct-sum-finite.md): the norm of $\mathcal H\oplus\mathcal H$.
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the graph of an operator.
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, second edition, Graduate Studies in Mathematics 157, American Mathematical Society (2014), §2.2, the definitions of closability and the closure, p. 72, in the [online edition the author posts with the AMS's permission](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf).
