# Adjoint and closure of the inverse of a densely defined operator

Let $\mathcal H$ be a separable complex Hilbert space, the standing setting of the source, with inner product $\langle\cdot,\cdot\rangle$ conjugate-linear in the first argument and linear in the second. An operator $B$ in $\mathcal H$ is a linear map $B\colon D(B)\to\mathcal H$ on a linear subspace $D(B)\subseteq\mathcal H$, with range $\operatorname{Ran}(B)=\{B\varphi:\varphi\in D(B)\}$. If $B$ is injective, its *inverse* $B^{-1}$ is the operator with domain $\operatorname{Ran}(B)$ that sends $B\varphi$ to $\varphi$. A densely defined $B$ has the adjoint $B^*$ with domain $D(B^*)$, the set of $\psi\in\mathcal H$ for which some $\tilde\psi\in\mathcal H$ satisfies $\langle\psi,B\varphi\rangle=\langle\tilde\psi,\varphi\rangle$ for every $\varphi\in D(B)$, and $B^*\psi=\tilde\psi$.

Let $A$ be a densely defined operator in $\mathcal H$.

1. If $A$ is injective and $\operatorname{Ran}(A)$ is dense in $\mathcal H$, then $A^*$ is injective, $A^{-1}$ is densely defined, and $(A^*)^{-1}=(A^{-1})^*$.
2. If $A$ is closable and its closure $\overline A$ is injective, then $A^{-1}$ is closable and $(\overline A)^{-1}=\overline{A^{-1}}$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Closable operator and its closure](closable-operator-and-closure.md)

## Proof depends on

- [Kernel of the adjoint of a densely defined operator](kernel-of-the-adjoint.md)
- [Closedness of the adjoint, and the closure as the double adjoint](adjoint-is-closed-and-closure-is-double-adjoint.md)

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, second edition, Graduate Studies in Mathematics 157, American Mathematical Society (2014), §2.2, Lemma 2.4 (iii), p. 73, with its proof, pp. 73–74, in the [online edition the author posts with the AMS's permission](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf).
