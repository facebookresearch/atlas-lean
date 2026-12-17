# Orthogonal decomposition and best approximation along an orthonormal family

Let $H$ be a complex Hilbert space, with inner product $\langle \cdot, \cdot \rangle$ conjugate-linear in the first argument and linear in the second, and let $(\varphi_j)_{j \in J}$ be an orthonormal family in $H$, indexed by an arbitrary set $J$. Write $V$ for the closure in $H$ of the linear span of $\{\varphi_j : j \in J\}$, the set of finite linear combinations of the $\varphi_j$.

Let $\psi \in H$. Then $\langle \varphi_j, \psi \rangle \neq 0$ for at most countably many $j \in J$, and the sums $\sum_{j \in J} |\langle \varphi_j, \psi \rangle|^2$ and

$$
\psi_\parallel = \sum_{j \in J} \langle \varphi_j, \psi \rangle \varphi_j
$$

are well defined: they converge, in $\mathbb{R}$ and in $H$ respectively, to a value that does not depend on the order of summation. Put $\psi_\perp = \psi - \psi_\parallel$. Then:

1. $\psi = \psi_\parallel + \psi_\perp$ with $\langle \psi_\parallel, \psi_\perp \rangle = 0$, and $\langle \varphi_j, \psi_\perp \rangle = 0$ for every $j \in J$;
2. $\|\psi\|^2 = \sum_{j \in J} |\langle \varphi_j, \psi \rangle|^2 + \|\psi_\perp\|^2$;
3. every $\hat\psi \in V$ satisfies $\|\psi - \hat\psi\| \ge \|\psi_\perp\|$, with equality if and only if $\hat\psi = \psi_\parallel$. Thus $\psi_\parallel$ is the unique vector of $V$ closest to $\psi$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Orthonormal family](orthonormal-family.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): the closed linear span $V$.

## Proof depends on

- [Bessel's inequality](bessel-inequality.md): applied to the restriction of the family to each finite set of indices, it bounds every finite partial sum of $\sum_j |\langle \varphi_j, \psi \rangle|^2$ by $\|\psi\|^2$.
- [Fourier coefficients along an orthonormal family tend to $0$](../weak-convergence-of-orthonormal-sequences/tendsto-inner-cofinite-zero.md): for each $\varepsilon > 0$ only finitely many coefficients have absolute value at least $\varepsilon$.
- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md): continuity of the inner product.

## Expansion

Attach the finite orthogonal decomposition of Teschl, Lemma 1.1, p. 44, and the finite Pythagoras identity (1.15), p. 46, used in the proof of Theorem 1.2.

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, American Mathematical Society, 2014, §1.2, Theorem 1.2, p. 46, with the discussion (1.14)–(1.17) on p. 46 that makes the sums well defined; the finite case is Lemma 1.1, p. 44.
