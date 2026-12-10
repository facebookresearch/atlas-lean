# Closable operator and its closure

Let $\mathcal H$ be a separable complex Hilbert space, the standing setting of the source, and give $\mathcal H^2=\mathcal H\oplus\mathcal H$ the Hilbert-space norm $\|(\psi,\tilde\psi)\|=(\|\psi\|^2+\|\tilde\psi\|^2)^{1/2}$. An operator $A$ in $\mathcal H$ is a linear map $A\colon D(A)\to\mathcal H$ defined on a linear subspace $D(A)\subseteq\mathcal H$, which need not be dense. Its *graph* is

$$\Gamma(A)=\{(\psi,A\psi):\psi\in D(A)\}\subseteq\mathcal H^2.$$

- $A$ is *closable* if for every sequence $(\psi_n)$ in $D(A)$ with $\psi_n\to0$ and $A\psi_n\to\tilde\psi$ in $\mathcal H$, one has $\tilde\psi=0$.
- If $A$ is closable, the closure of $\Gamma(A)$ in $\mathcal H^2$ is the graph of exactly one operator $\overline A$, the *closure* of $A$. Thus $D(\overline A)$ consists of the $\psi\in\mathcal H$ for which there is a sequence $(\psi_n)$ in $D(A)$ with $\psi_n\to\psi$ and $(A\psi_n)$ convergent, and then $\overline A\psi=\lim_n A\psi_n$.
- $A$ is *closed* when $\Gamma(A)$ is closed in $\mathcal H^2$; a closed operator is closable and equals its closure.

## Depends on

- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../hilbert-spaces/hilbert-direct-sum-finite.md): the norm of $\mathcal H^2$.
- [Closedness of a partial linear map](../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, second edition, Graduate Studies in Mathematics 157, American Mathematical Society (2014), §2.2, the definitions of the graph, closable operators, the closure and closed operators, p. 72, in the [online edition the author posts with the AMS's permission](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf).
