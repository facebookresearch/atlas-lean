# Kernel of the adjoint of a densely defined operator

Let $\mathcal H$ be a separable complex Hilbert space, the standing setting of the source, with inner product $\langle\cdot,\cdot\rangle$ conjugate-linear in the first argument and linear in the second. Let $A\colon D(A)\to\mathcal H$ be a linear map on a dense linear subspace $D(A)\subseteq\mathcal H$. Its adjoint $A^*$ has domain $D(A^*)$, the set of $\psi\in\mathcal H$ for which some $\tilde\psi\in\mathcal H$ satisfies $\langle\psi,A\varphi\rangle=\langle\tilde\psi,\varphi\rangle$ for every $\varphi\in D(A)$, and $A^*\psi=\tilde\psi$.

Write $\operatorname{Ran}(A)=\{A\varphi:\varphi\in D(A)\}$, $\operatorname{Ker}(A^*)=\{\psi\in D(A^*):A^*\psi=0\}$, and $M^\perp=\{\psi\in\mathcal H:\langle\psi,m\rangle=0\text{ for every }m\in M\}$ for a subset $M\subseteq\mathcal H$. Then

$$\operatorname{Ker}(A^*)=\operatorname{Ran}(A)^\perp.$$

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, second edition, Graduate Studies in Mathematics 157, American Mathematical Society (2014), §2.2, equation (2.21), p. 68 (proof left as Problem 2.4, p. 76), with the adjoint (2.20), p. 67, in the [online edition the author posts with the AMS's permission](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf).
