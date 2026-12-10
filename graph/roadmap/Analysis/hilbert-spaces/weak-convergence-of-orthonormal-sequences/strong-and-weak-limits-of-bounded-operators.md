# Strong and weak limits of sequences of bounded operators

Let $H$ be a separable complex Hilbert space, with inner product $\langle \cdot, \cdot \rangle$ conjugate-linear in the first argument and linear in the second, and let $\mathfrak{L}(H)$ be the space of bounded linear operators $H \to H$ with the operator norm $\|\cdot\|$. For $A_n, A \in \mathfrak{L}(H)$ ($n \in \mathbb{N}$):

- $A_n$ converges strongly to $A$, $\mathop{\text{s-lim}}_{n \to \infty} A_n = A$, if $A_n \psi \to A \psi$ in norm for every $\psi \in H$, and $(A_n)$ is a strong Cauchy sequence if $(A_n \psi)_{n \in \mathbb{N}}$ is a Cauchy sequence in $H$ for every $\psi \in H$;
- $A_n$ converges weakly to $A$, $\mathop{\text{w-lim}}_{n \to \infty} A_n = A$, if $A_n \psi \rightharpoonup A \psi$, that is, $\langle \varphi, A_n \psi \rangle \to \langle \varphi, A \psi \rangle$, for all $\varphi, \psi \in H$, and $(A_n)$ is a weak Cauchy sequence if $(\langle \varphi, A_n \psi \rangle)_{n \in \mathbb{N}}$ is a Cauchy sequence of complex numbers for all $\varphi, \psi \in H$.

Then, for sequences $(A_n)$ in $\mathfrak{L}(H)$ and $A \in \mathfrak{L}(H)$:

1. if $\mathop{\text{s-lim}}_{n \to \infty} A_n = A$, then $\|A\| \le \liminf_{n \to \infty} \|A_n\|$;
2. every strong Cauchy sequence $(A_n)$ is bounded: there is a constant $C$ with $\|A_n\| \le C$ for every $n$;
3. if $\|A_n\| \le C$ for every $n$, for some constant $C$, and $A_n \psi \to A \psi$ for every $\psi$ in some dense subset of $H$, then $\mathop{\text{s-lim}}_{n \to \infty} A_n = A$.

The same three statements hold with strong convergence replaced by weak convergence:

4. if $\mathop{\text{w-lim}}_{n \to \infty} A_n = A$, then $\|A\| \le \liminf_{n \to \infty} \|A_n\|$;
5. every weak Cauchy sequence $(A_n)$ is bounded: there is a constant $C$ with $\|A_n\| \le C$ for every $n$;
6. if $\|A_n\| \le C$ for every $n$, for some constant $C$, and $A_n \psi \rightharpoonup A \psi$ for every $\psi$ in some dense subset of $H$, then $\mathop{\text{w-lim}}_{n \to \infty} A_n = A$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/bounded-linear-operator.md)
- [Weak convergence in a Hilbert space](weak-convergence-in-a-hilbert-space.md)

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../operator-theory/bounded-operators/uniform-boundedness-principle/uniform-boundedness-principle.md)
- [Weak Cauchy sequences in a separable Hilbert space are bounded](weak-cauchy-sequences-are-bounded.md)
- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, §1.6, Lemma 1.14, pp. 57–58, with the definitions (1.50) and (1.51) of strong and weak convergence of operators, pp. 56–57. The book assumes all Hilbert spaces to be separable from §1.2, p. 48, on.
