# Doubly efficient PIR from Ring-LWE

Lin, Mook and Wichs constructed doubly efficient private information retrieval: after a public preprocessing of the database, each query costs polylogarithmic work for client and server, assuming Ring-LWE.

**Theorem (Lin–Mook–Wichs, 2023).** Let $\lambda$ be the security parameter and $\varepsilon > 0$ a constant. Assuming the Ring-LWE assumption, there is an unkeyed doubly efficient private information retrieval scheme with the following properties for every database $D \in \{0,1\}^N$ with $N \le 2^{\lambda}$: a deterministic public preprocessing maps $D$ to an encoding $\tilde D$ of size $O(N^{1+\varepsilon})$ in time $O(N^{1+\varepsilon})$, up to factors polynomial in $\lambda$; to retrieve $D_i$, the client, who has no secret state related to $D$, sends a query computed in time $\mathrm{poly}(\lambda, \log N)$, the server answers by reading $\mathrm{poly}(\lambda, \log N)$ positions of $\tilde D$ and computing in time $\mathrm{poly}(\lambda, \log N)$, and the client decodes $D_i$ in time $\mathrm{poly}(\lambda, \log N)$; correctness holds except with probability negligible in $\lambda$; and for any two indices $i, j$, queries for $i$ and for $j$ are computationally indistinguishable, even for many queries made with fresh client randomness. As a separate consequence, assuming in addition the circular security of a Ring-LWE based fully homomorphic encryption scheme, there is fully homomorphic RAM computation in which a RAM program with running time $T$ is evaluated homomorphically on encrypted data in time $T^{1+\varepsilon} \cdot \mathrm{polylog}$ in the input size, after a preprocessing of the encrypted data.

## Expansion

The scheme encodes $D$ as a multivariate polynomial $F$ of low degree in each variable over a ring, and the client sends its index $i$ hidden as an encryption, under a Ring-LWE based somewhat homomorphic scheme, of a point $x_i$ with $F(x_i) = D_i$. The server must evaluate $F$ homomorphically on the encrypted point, which naively takes time linear in $N$. The key idea is that, for suitable homomorphic schemes, homomorphic evaluation reduces to evaluating $F$ in the clear on the ciphertext components modulo many small primes; by the Chinese remainder theorem, the preprocessing stores tables of $F$ over all points modulo each small prime, recursively, so that each evaluation becomes a polylogarithmic number of table lookups. The total table size is $N^{1+\varepsilon}$ for parameters chosen according to $\varepsilon$.

Key unstated prerequisites needed before this node is ready for formalization:

- Doubly efficient PIR without keys: public preprocessing, query privacy and sublinear server work.
- Ring-LWE based somewhat homomorphic encryption and its evaluation via the ciphertext ring structure.
- Fast polynomial evaluation by preprocessing (Kedlaya–Umans style tables) over small moduli.

## Depends on

- [Client-preprocessing single-server PIR](client-preprocessing-pir.md)
- [Hardness of Ring-LWE from worst-case problems on ideal lattices](../../../public-key/isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/ring-lwe-hardness.md)

## Proof depends on

- [Hardness of Ring-LWE from worst-case problems on ideal lattices](../../../public-key/isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/ring-lwe-hardness.md)

## Sources

- W.-K. Lin, E. Mook and D. Wichs, "Doubly Efficient Private Information Retrieval and Fully Homomorphic RAM Computation from Ring LWE", Proc. 55th ACM STOC (2023), 595–608, [https://doi.org/10.1145/3564246.3585175](https://doi.org/10.1145/3564246.3585175) (the main theorem on doubly efficient PIR from Ring-LWE, and the separate theorem on fully homomorphic RAM computation under circular security).
