# Weak convergence in a Hilbert space

Let $H$ be a complex Hilbert space, with inner product $\langle \cdot, \cdot \rangle$ conjugate-linear in the first argument and linear in the second. A sequence $(\psi_n)_{n \in \mathbb{N}}$ in $H$ *converges weakly* to $\psi \in H$, written $\psi_n \rightharpoonup \psi$ or $\mathop{\text{w-lim}}_{n \to \infty} \psi_n = \psi$, if

$$
\langle \varphi, \psi_n \rangle \to \langle \varphi, \psi \rangle \quad \text{as } n \to \infty \qquad \text{for every } \varphi \in H,
$$

or equivalently, taking complex conjugates, $\langle \psi_n, \varphi \rangle \to \langle \psi, \varphi \rangle$ for every $\varphi \in H$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)

## Related topics

- [Weak topology and weak convergence](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/README.md): testing by continuous linear functionals.
- [Riesz representation theorem for Hilbert spaces](../riesz-representation-hilbert.md): represents those functionals by inner products.

## Sources

- J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001, [Chapter 8 (author-hosted)](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf), §8.6, p. 204 (definition of weak convergence, in the form $\langle x_n, y \rangle \to \langle x, y \rangle$); complex inner products linear in the second argument are fixed in Definition 6.1, p. 125.
- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, §1.6, (1.49), p. 55.
