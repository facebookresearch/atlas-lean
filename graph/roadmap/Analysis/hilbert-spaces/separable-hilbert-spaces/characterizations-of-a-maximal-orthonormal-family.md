# Characterizations of a maximal orthonormal family

Let $H$ be a complex Hilbert space, with inner product $\langle \cdot, \cdot \rangle$ conjugate-linear in the first argument and linear in the second, and let $(\varphi_j)_{j \in J}$ be an orthonormal family in $H$, indexed by an arbitrary set $J$. For $\psi \in H$ the sums $\sum_{j \in J} \langle \varphi_j, \psi \rangle \varphi_j$ and $\sum_{j \in J} |\langle \varphi_j, \psi \rangle|^2$ have at most countably many nonzero terms and converge independently of the order of summation. The following conditions are equivalent:

1. $\{\varphi_j : j \in J\}$ is a maximal orthonormal set: it is not a proper subset of any orthonormal subset of $H$;
2. every $\psi \in H$ satisfies $\psi = \sum_{j \in J} \langle \varphi_j, \psi \rangle \varphi_j$;
3. every $\psi \in H$ satisfies Parseval's relation $\|\psi\|^2 = \sum_{j \in J} |\langle \varphi_j, \psi \rangle|^2$;
4. if $\psi \in H$ and $\langle \varphi_j, \psi \rangle = 0$ for every $j \in J$, then $\psi = 0$.

An orthonormal family with these properties is called an orthonormal basis of $H$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Orthonormal family](orthonormal-family.md)

## Proof depends on

- [Orthogonal decomposition and best approximation along an orthonormal family](orthogonal-decomposition-along-an-orthonormal-family.md): the decomposition $\psi = \psi_\parallel + \psi_\perp$ and the identity for $\|\psi\|^2$.

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, §1.2, Theorem 1.3 and the definition of an orthonormal basis before it, p. 47; the sums are those of (1.16)–(1.17), p. 46.
