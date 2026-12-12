# Cryptographic invariant maps and isogeny-based multiparty NIKE

A cryptographic $n$-linear invariant map assigns an isomorphism invariant to tuples of elements without requiring a group structure on the target, generalizing multilinear maps and yielding $n$-party non-interactive key exchange (NIKE) from products of isogenous elliptic curves.

Let $n \ge 2$ be an integer, let $G$ be a cyclic group of order $q$ (or more generally a set equipped with an action of a commutative monoid/group $M$ of secret transformations), and let $T$ be an arbitrary target set (not necessarily carrying a group operation). An **$n$-linear cryptographic invariant map** is an efficiently computable map $e : G^n \to T$ satisfying the **invariance property**

$$
e(a_1 g_1, \dots, a_n g_n) = e(g_1, \dots, g_n) \qquad \text{whenever } a_1 a_2 \cdots a_n = 1
$$

(or equivalently, in the **symmetric multiplicative form**, $e(a_1 g, \dots, a_n g)$ depends only on the product $a_1 \cdots a_n$ and $g$, while remaining non-degenerate and hard to invert/distinguish under a computational Diffie–Hellman-type assumption).

1. **Multiparty NIKE from invariant maps:** Given public generator $g$, party $i \in \{1, \dots, n + 1\}$ samples secret $s_i$, publishes $p_i = s_i \cdot g$, and computes the shared key $K = e(s_i \cdot p_1, p_2, \dots, \widehat{p_i}, \dots, p_{n+1})$ (using the invariance of $e$ under shifting scalar factors across arguments).
2. **Isogeny framework (Boneh–Glass–Krashen–Lauter–Lubicz–Miret–Sutherland):** Choosing $n$-tuples of mutually isogenous elliptic curves $(E_1, \dots, E_n)$ connected by secret cyclic isogenies $\phi_i : E_0 \to E_i$ (or ideals in a commutative endomorphism ring) yields a candidate invariant map by sending the abelian variety $A = E_1 \times \dots \times E_n$ (equipped with a suitable polarization) to an isomorphism invariant of $A$ in the moduli space $\mathcal{A}_n$, reducing $n$-party isogeny NIKE to efficiently computing invariants of polarized products of isogenous elliptic curves.

## Depends on

- [The CSIDH class group action on F_p-rational supersingular curves](../supersingular-isogenies-and-quaternion-orders/csidh-group-action.md)
- [Bilinear groups](../../advanced-encryption-and-pairings/bilinear-groups.md)

## Proof depends on

None.

## Sources

- D. Boneh, D. Glass, D. Krashen, K. Lauter, S. Sharif, A. Silverberg, M. Tibouchi, and M. Zhandry, "Multiparty non-interactive key exchange and more from isogenies on elliptic curves", *Journal of Mathematical Cryptology* **14** (2020), 5–14, [doi:10.1515/jmc-2019-0047](https://doi.org/10.1515/jmc-2019-0047), Sections 2 and 3.
