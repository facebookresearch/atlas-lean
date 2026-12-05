# Halevi–Shoup homomorphic linear transformations on packed ciphertexts

Any $E$-linear map on $d$ CRT-packed slots over a slot ring $E$ in BGV or BFV decomposes into $d$ slot diagonals and evaluates homomorphically using $O(\sqrt{d})$ Galois slot rotations via baby-step giant-step grouping.

Let $R_{p^r} = \mathbb{Z}_{p^r}[X]/(\Phi_m(X))$ split by the Chinese remainder theorem into $d \ge 1$ isomorphic plaintext slots $E_0 \times \dots \times E_{d-1} \cong E^d$ permuted cyclically by a Galois automorphism $\rho$ of order $d$. Let $M \in E^{d \times d}$ be an $E$-linear transformation on the slot vector $v \in E^d$ (general $\mathbb{Z}_{p^r}$-linear maps on extension-ring slots decompose similarly by combining $\rho$ with Frobenius automorphisms). Define the $k$-th generalized diagonal vector $u_k \in E^d$ by $(u_k)_i = M_{i, (i + k) \bmod d}$ for $0 \le k < d$, and set $u_k = 0$ for all $k \ge d$.

**Lemma (Halevi–Shoup).**

1. (*Diagonal identity*) For every slot vector $v \in E^d$,

$$
M v = \sum_{k=0}^{d-1} u_k \odot \rho^k(v),
$$

where $\odot$ denotes slotwise multiplication and $\rho^k(v)$ cyclically shifts slots by $k$.
2. (*Baby-step giant-step evaluation*) Choosing integers $g_1, g_2 \ge 1$ with $g_1 g_2 \ge d$ and writing $k = j g_1 + i$ ($0 \le i < g_1$, $0 \le j < g_2$), rewriting the sum as

$$
M v = \sum_{j=0}^{g_2 - 1} \rho^{j g_1}\!\left(\sum_{i=0}^{g_1 - 1} \rho^{-j g_1}(u_{j g_1 + i}) \odot \rho^i(v)\right)
$$

evaluates $M v$ homomorphically with at most $g_1 + g_2 - 2 = O(\sqrt{d})$ Galois key-switching rotations (taking $g_1 = \lceil \sqrt{d} \rceil$) and multiplicative depth $1$ in plaintext constants.

## Proof sketch

For coordinate $i \in \{0, \dots, d - 1\}$, the $i$-th entry of $\sum_{k=0}^{d-1} u_k \odot \rho^k(v)$ equals

$$
\sum_{k=0}^{d-1} M_{i, (i + k) \bmod d} v_{(i + k) \bmod d} = (M v)_i.
$$

Because $\rho$ is a ring automorphism acting coordinatewise on slots, $\rho^{j g_1}$ distributes over slotwise products and sums, so factoring $\rho^{j g_1}$ outside the inner sum pre-rotates the plaintext diagonals by $\rho^{-j g_1}$ at zero ciphertext cost, requiring only $g_1 - 1$ baby-step rotations of the ciphertext and $g_2 - 1$ giant-step rotations of the accumulated sums.

## Depends on

- [CRT packing of plaintext slots](crt-plaintext-slots.md)
- [Galois automorphisms rotate plaintext slots](galois-slot-rotations.md)

## Proof depends on

- [CRT packing of plaintext slots](crt-plaintext-slots.md)
- [Galois automorphisms rotate plaintext slots](galois-slot-rotations.md)

## Sources

- S. Halevi and V. Shoup, "Bootstrapping for HElib", *Journal of Cryptology* 34, 2021, Section 4 ([DOI 10.1007/s00145-020-09368-7](https://doi.org/10.1007/s00145-020-09368-7)).
