# Polynomial-time cryptanalysis of LPS and Morgenstern expander-graph hash functions

Both collision finding (Tillich–Zémor) and preimage finding (Petit–Lauter–Quisquater) for the LPS and Morgenstern Ramanujan-graph hash functions are solvable in probabilistic polynomial time in $\log q$ by lifting $\mathrm{PSL}_2(\mathbb{F}_q)$ matrices to integer quaternions of prime-power norm $p^k$.

Let $X^{p, q} = \operatorname{Cay}(\mathrm{PSL}_2(\mathbb{F}_q), S_{p, q})$ be the Lubotzky–Phillips–Sarnak Ramanujan graph with fixed small prime $p \equiv 1 \pmod{4}$ and large prime $q \equiv 1 \pmod{4}$ (with $\left(\frac{p}{q}\right) = 1$), and let $H$ be the corresponding non-backtracking expander-graph hash function.

1. **Collision finding (Tillich–Zémor):** For any prime $q$, nontrivial collisions in $H$ (short cycles in $X^{p, q}$) can be found in probabilistic polynomial time in $\log q$ by lifting diagonal or special matrices in $\mathrm{PSL}_2(\mathbb{F}_q)$ to integer quaternions of norm $p^k$ via Cornacchia's algorithm and factoring into norm-$p$ generators in the Lipschitz/Hurwitz order.
2. **Preimage finding (Petit–Lauter–Quisquater):** Given any target vertex $M \in \mathrm{PSL}_2(\mathbb{F}_q)$, one can compute a short non-backtracking path in $X^{p, q}$ from $I$ to $M$ (a preimage of $M$ under $H$) in heuristic probabilistic polynomial time $O(\operatorname{poly}(\log q))$ by:
   - expressing $M$ as a product of at most three diagonal/triangular matrices (Bruhat/Gauss decomposition) and lifting each factor to an integer quaternion $\alpha = (a_0, a_1, a_2, a_3)$ congruent to a scalar multiple of the factor modulo $q$ with norm $a_0^2 + a_1^2 + a_2^2 + a_3^2 = p^k$ ($k = O(\log q)$);
   - uniquely factoring $\alpha$ into $k$ norm-$p$ quaternions in $S_{p, q}$ using Euclidean division in the Hurwitz quaternion order.

An analogous polynomial-time preimage attack breaks the Morgenstern hash function over $\mathbb{F}_{2^n}$ by solving norm equations in $\mathbb{F}_2[x]$.

## Depends on

- [Lubotzky–Phillips–Sarnak (LPS) Ramanujan Cayley graphs](lubotzky-phillips-sarnak-ramanujan-graphs.md)
- [Non-backtracking expander-graph walk hash function](expander-graph-walk-hash-function.md)

## Proof depends on

- [Lubotzky–Phillips–Sarnak (LPS) Ramanujan Cayley graphs](lubotzky-phillips-sarnak-ramanujan-graphs.md)

## Expansion

Break down into: (1) Bruhat decomposition of $M \in \mathrm{PSL}_2(\mathbb{F}_q)$ into diagonal/triangular factors; (2) reduction of lifting a diagonal matrix $\operatorname{diag}(\lambda, \lambda^{-1})$ to solving a binary quadratic form $x^2 + y^2 = p^k - q^2(\cdots)$ via Cornacchia's algorithm (finding a prime value $p^k - m$ in $O(\log q)$ trials); (3) unique factorization of primitive odd-norm integer quaternions of norm $p^k$ into $k$ generators in $S_{p,q}$.

## Sources

- G. Zémor and J.-P. Tillich, "Collisions for the LPS expander graph hash function", in *EUROCRYPT 2008*, Lecture Notes in Computer Science 4965, Springer, 2008, pp. 455–466, [doi:10.1007/978-3-540-78967-3_26](https://doi.org/10.1007/978-3-540-78967-3_26).
- C. Petit, K. Lauter, and J.-J. Quisquater, "Full cryptanalysis of LPS and Morgenstern hash functions", in *SCN 2008*, Lecture Notes in Computer Science 5229, Springer, 2008, pp. 263–277, [doi:10.1007/978-3-540-85912-3_18](https://doi.org/10.1007/978-3-540-85912-3_18), Section 3 and Section 4.
