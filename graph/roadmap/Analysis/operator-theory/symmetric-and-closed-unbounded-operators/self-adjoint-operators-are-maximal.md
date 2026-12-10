# Self-adjoint operators have no proper symmetric extensions

Let $\mathcal H$ be a separable complex Hilbert space, the standing setting of the source, with inner product $\langle\cdot,\cdot\rangle$ conjugate-linear in the first argument and linear in the second. An operator $A$ in $\mathcal H$ is a linear map $A\colon D(A)\to\mathcal H$ on a linear subspace $D(A)\subseteq\mathcal H$. For operators $A$ and $B$, write $A\subseteq B$ when $D(A)\subseteq D(B)$ and $B\varphi=A\varphi$ for every $\varphi\in D(A)$, and $A=B$ when both $A\subseteq B$ and $B\subseteq A$. A densely defined operator $A$ is *self-adjoint* when $A=A^*$, domains included, where $A^*$ is its adjoint.

Let $A$ be a self-adjoint operator in $\mathcal H$, and let $B$ be a symmetric operator in $\mathcal H$, that is, $D(B)$ is dense and $\langle\varphi,B\psi\rangle=\langle B\varphi,\psi\rangle$ for all $\varphi,\psi\in D(B)$. If $A\subseteq B$, then $A=B$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the adjoint and self-adjointness.
- [Symmetric operator](symmetric-operator.md)

## Proof depends on

- [Extending a densely defined operator shrinks its adjoint](adjoint-reverses-inclusion.md)

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, second edition, Graduate Studies in Mathematics 157, American Mathematical Society (2014), §2.2, Corollary 2.2, p. 69, with self-adjointness defined on p. 68, in the [online edition the author posts with the AMS's permission](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf).
