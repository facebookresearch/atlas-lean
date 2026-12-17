# Bounded sequences in a separable Hilbert space have weakly convergent subsequences

Let $H$ be a separable complex Hilbert space, with inner product $\langle \cdot, \cdot \rangle$ conjugate-linear in the first argument and linear in the second. Let $(\psi_n)_{n \in \mathbb{N}}$ be a bounded sequence in $H$: there is a constant $C$ with $\|\psi_n\| \le C$ for every $n$. Then $(\psi_n)$ has a weakly convergent subsequence: there are indices $n_1 < n_2 < \cdots$ and a vector $\psi \in H$ such that $\psi_{n_m} \rightharpoonup \psi$ as $m \to \infty$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Weak convergence in a Hilbert space](weak-convergence-in-a-hilbert-space.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [A separable Hilbert space admits a countable Hilbert basis](../separable-hilbert-spaces/exists-countable-hilbert-basis.md): supplies countably many coordinates, along which a diagonal argument extracts the subsequence.
- [Characterizations of a maximal orthonormal family](../separable-hilbert-spaces/characterizations-of-a-maximal-orthonormal-family.md): with the bound on $\|\psi_n\|$, convergence of the coefficients makes the subsequence a weak Cauchy sequence.
- [Weak Cauchy sequences in a separable Hilbert space converge weakly](weak-cauchy-sequences-converge-weakly.md)

## Expansion

Attach the step from convergence of the Hilbert-basis coefficients of a bounded sequence to the weak Cauchy property. Attach the diagonal subsequence lemma for countably many bounded sequences of complex numbers used in Teschl, §1.6, proof of Lemma 1.13.

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, §1.6, Lemma 1.13, p. 56. The book assumes all Hilbert spaces to be separable from §1.2, p. 48, on.
