# A CGL endpoint preimage gives an isogeny chain of the prescribed length

Let $p$ and $\ell$ be distinct primes with $p\equiv 1\pmod{12}$, and let $n\ge 1$ be an integer. Fix the Charles–Goren–Lauter endpoint walk $h$ on the supersingular $\ell$-isogeny graph, with a representative $E_j$ for each vertex $j$, start curve $E_{j_0}$ and the injective edge labellings of the walk. All maps are over $k=\overline{\mathbb F}_p$.

Suppose $d\in\{0,\ldots,\ell-1\}^n$ satisfies $h(d)=y$, where $y\in\mathbb F_{p^2}$ is the full endpoint $j$-invariant. Then the steps of $d$ form a chain of exactly $n$ separable isogenies of degree $\ell$ without backtracking. Their composite

$$
f_d\colon E_{j_0}\longrightarrow E_y
$$

is a cyclic isogeny of degree $\ell^n$. For any elliptic curve $E'$ over $k$ with $j(E')=y$, there is an isomorphism $\iota\colon E_y\to E'$ over $k$, and $\iota\circ f_d$ is an isogeny of degree $\ell^n$ to $E'$.

This implication assumes a preimage. It asserts neither that every vertex occurs at length $n$ nor that the map to a prescribed curve descends to $\mathbb F_{p^2}$.

## Depends on

- [The Charles–Goren–Lauter walk with endpoint output](cgl-endpoint-walk-hash.md)
- [Supersingular l-isogeny graphs](supersingular-isogeny-graph.md)
- [Supersingular elliptic curves and isogenies](supersingular-curves.md)
- [Isogeny of elliptic curves](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [Composition of isogenies](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/comp.md)
- [Chain of isogenies without backtracking](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-chains-and-supersingular-graphs/isogeny-chain-without-backtracking.md)
- [Cyclic isogeny](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-chains-and-supersingular-graphs/cyclic-isogeny.md)

## Proof depends on

- [A chain without backtracking composes to a cyclic isogeny](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-chains-and-supersingular-graphs/non-backtracking-chain-composes-to-cyclic-isogeny.md)
- [Degrees of isogenies multiply under composition](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/degree-is-multiplicative.md)
- Equal $j$-invariants give an isomorphism over the algebraic closure (Galbraith, Theorem 9.3.6).

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer and Anna Puskás, *Ramanujan graphs in cryptography*, [arXiv:1806.05709v2](https://arxiv.org/pdf/1806.05709v2), §2, pp. 4–5 (geometric vertices and degrees), §3, p. 8, Problem 2 and the surrounding discussion (preimages and exact path length), Definition 4.1 and Lemma 4.4 (cyclic composite). Published in [Research Directions in Number Theory](https://doi.org/10.1007/978-3-030-19478-9_1), 2019, pp. 1–40 (not read; unverified).
- Aurel Page and Benjamin Wesolowski, *The supersingular Endomorphism Ring and One Endomorphism problems are equivalent*, [arXiv:2309.10432v2](https://arxiv.org/pdf/2309.10432v2), §8.1, p. 37 (one digit per non-backtracking step, restricted here to length $n$). Published in [EUROCRYPT 2024](https://doi.org/10.1007/978-3-031-58751-1_14), pp. 388–417 (not read; unverified).
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, extended and corrected version 2.0, [Chapter 9](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf), Theorem 9.3.6 (geometric isomorphism), and [Chapter 25](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch25.pdf), §25.3.3 (field of the maps). Cambridge University Press edition, 2012 (not read; unverified).
- Luca De Feo, *Mathematics of Isogeny Based Cryptography*, lecture notes, [arXiv:1711.04062v1](https://arxiv.org/pdf/1711.04062v1), §13, Problem 4 (path formulation).
- Original reference: Denis X. Charles, Eyal Z. Goren and Kristin E. Lauter, [Cryptographic Hash Functions from Expander Graphs](https://doi.org/10.1007/s00145-007-9002-x), *Journal of Cryptology* 22 (2009), 93–113, Problem 3 and Theorem 2 with its proof (not read; unverified).
