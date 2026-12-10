# Closedness of the adjoint, and the closure as the double adjoint

Let $\mathcal H$ be a separable complex Hilbert space, the standing setting of the source, with inner product $\langle\cdot,\cdot\rangle$ conjugate-linear in the first argument and linear in the second. Let $A\colon D(A)\to\mathcal H$ be a linear map on a dense linear subspace $D(A)\subseteq\mathcal H$. Its adjoint $A^*$ has domain $D(A^*)$, the set of $\psi\in\mathcal H$ for which some $\tilde\psi\in\mathcal H$ satisfies $\langle\psi,A\varphi\rangle=\langle\tilde\psi,\varphi\rangle$ for every $\varphi\in D(A)$, and $A^*\psi=\tilde\psi$. When $D(A^*)$ is dense, $A^{**}=(A^*)^*$.

1. $A^*$ is closed: its graph $\{(\psi,A^*\psi):\psi\in D(A^*)\}$ is closed in $\mathcal H\oplus\mathcal H$.
2. $A$ is closable if and only if $D(A^*)$ is dense in $\mathcal H$. In this case $\overline A=A^{**}$ and $(\overline A)^*=A^*$, where $\overline A$ is the closure of $A$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Closable operator and its closure](closable-operator-and-closure.md)

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, second edition, Graduate Studies in Mathematics 157, American Mathematical Society (2014), §2.2, Lemma 2.4 (i) and (ii), p. 73, in the [online edition the author posts with the AMS's permission](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf).
