# Weak Cauchy sequences in a separable Hilbert space converge weakly

Let $H$ be a separable complex Hilbert space, with inner product $\langle \cdot, \cdot \rangle$ conjugate-linear in the first argument and linear in the second. Let $(\psi_n)_{n \in \mathbb{N}}$ be a weak Cauchy sequence in $H$: for every $\varphi \in H$, the sequence of complex numbers $(\langle \varphi, \psi_n \rangle)_{n \in \mathbb{N}}$ is a Cauchy sequence. Then there is $\psi \in H$ such that $\psi_n \rightharpoonup \psi$, that is, $\langle \varphi, \psi_n \rangle \to \langle \varphi, \psi \rangle$ for every $\varphi \in H$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Weak convergence in a Hilbert space](weak-convergence-in-a-hilbert-space.md)

## Proof depends on

- [Testing weak convergence on a dense subset of a Hilbert space](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/weak-limits-in-square-integrable-functions/testing-weak-convergence-on-a-dense-set.md): apply the dense-set criterion to the span of the countable Hilbert basis.
- [A separable Hilbert space admits a countable Hilbert basis](../separable-hilbert-spaces/exists-countable-hilbert-basis.md)
- [Characterizations of a maximal orthonormal family](../separable-hilbert-spaces/characterizations-of-a-maximal-orthonormal-family.md): expansion of a vector in an orthonormal basis.
- [Weak Cauchy sequences in a separable Hilbert space are bounded](weak-cauchy-sequences-are-bounded.md)
- [Bessel's inequality](../separable-hilbert-spaces/bessel-inequality.md): applied to each finite set of basis vectors before passing to the limits of the coefficients, it bounds the finite partial sums of their squares.

## Expansion

Attach the convergence of an orthogonal series with square-summable coefficients, from the finite Pythagoras identity (1.15) in Teschl, §1.2, p. 46, used in the proof of Lemma 1.12 (iii).

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, §1.6, Lemma 1.12 (iii), p. 56, with the definition of a weak Cauchy sequence on p. 56. The book assumes all Hilbert spaces to be separable from §1.2, p. 48, on.
