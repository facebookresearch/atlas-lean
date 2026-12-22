# Weak Cauchy sequences in a separable Hilbert space are bounded

Let $H$ be a separable complex Hilbert space, with inner product $\langle \cdot, \cdot \rangle$ conjugate-linear in the first argument and linear in the second. Let $(\psi_n)_{n \in \mathbb{N}}$ be a weak Cauchy sequence in $H$: for every $\varphi \in H$, the sequence of complex numbers $(\langle \varphi, \psi_n \rangle)_{n \in \mathbb{N}}$ is a Cauchy sequence. Then $(\psi_n)$ is bounded: there is a constant $C$ with $\|\psi_n\| \le C$ for every $n \in \mathbb{N}$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md): applied to the functionals $\varphi \mapsto \langle \psi_n, \varphi \rangle$.
- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md): boundedness of each inner-product functional.
- [Riesz representation theorem for Hilbert spaces](../riesz-representation-hilbert.md): the functional $\varphi \mapsto \langle \psi_n, \varphi \rangle$ has operator norm $\|\psi_n\|$.

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, §1.6, Lemma 1.12 (ii), p. 56, with the definition of a weak Cauchy sequence on p. 56. The book assumes all Hilbert spaces to be separable from §1.2, p. 48, on.
