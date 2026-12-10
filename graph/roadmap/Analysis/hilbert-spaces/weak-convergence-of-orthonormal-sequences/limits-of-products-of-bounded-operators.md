# Limits of products of convergent sequences of bounded operators

Let $H$ be a separable complex Hilbert space, with inner product $\langle \cdot, \cdot \rangle$ conjugate-linear in the first argument and linear in the second, and let $\mathfrak{L}(H)$ be the space of bounded linear operators $H \to H$ with the operator norm $\|\cdot\|$. For $T_n, T \in \mathfrak{L}(H)$, write $\mathop{\text{s-lim}}_{n \to \infty} T_n = T$ if $T_n \psi \to T \psi$ in norm for every $\psi \in H$ (strong convergence), and $\mathop{\text{w-lim}}_{n \to \infty} T_n = T$ if $\langle \varphi, T_n \psi \rangle \to \langle \varphi, T \psi \rangle$ for all $\varphi, \psi \in H$ (weak convergence).

Let $(A_n)_{n \in \mathbb{N}}$ and $(B_n)_{n \in \mathbb{N}}$ be sequences in $\mathfrak{L}(H)$ and let $A, B \in \mathfrak{L}(H)$. Then:

1. if $\mathop{\text{s-lim}} A_n = A$ and $\mathop{\text{s-lim}} B_n = B$, then $\mathop{\text{s-lim}} A_n B_n = AB$;
2. if $\mathop{\text{w-lim}} A_n = A$ and $\mathop{\text{s-lim}} B_n = B$, then $\mathop{\text{w-lim}} A_n B_n = AB$;
3. if $\|A_n - A\| \to 0$ and $\mathop{\text{w-lim}} B_n = B$, then $\mathop{\text{w-lim}} A_n B_n = AB$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/bounded-linear-operator.md)

## Proof depends on

- [Strong and weak limits of sequences of bounded operators](strong-and-weak-limits-of-bounded-operators.md): strongly and weakly convergent sequences of operators are bounded in norm.

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, §1.6, Lemma 1.15, p. 58, with the definitions (1.50) and (1.51) of strong and weak convergence of operators, pp. 56–57. The book assumes all Hilbert spaces to be separable from §1.2, p. 48, on.
