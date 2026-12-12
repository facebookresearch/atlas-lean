# Two-server PIR with subpolynomial communication

Dvir and Gopi constructed two-server private information retrieval with information-theoretic privacy and communication subpolynomial in the database size, the first two-server scheme below $n^{1/3}$.

**Theorem (Dvir–Gopi, 2016).** For every $n \ge 2$ there is a one-round two-server private information retrieval scheme for databases $x \in \{0,1\}^n$ held by both servers, in which a user who wants $x_i$ sends one query to each server and receives one answer from each, such that: (correctness) the user always outputs $x_i$; (privacy) for each server separately, the distribution of the query it receives is the same for every index $i \in [n]$, against computationally unbounded servers that do not communicate with each other; and (communication) the total number of bits exchanged is $n^{O(\sqrt{\log \log n / \log n})} = 2^{O(\sqrt{\log n \cdot \log \log n})}$.

## Expansion

The construction uses a matching-vector family over $\mathbb{Z}_6$: vectors $u_1, \dots, u_n, v_1, \dots, v_n \in \mathbb{Z}_6^k$ with $\langle u_i, v_i \rangle = 0$ and $\langle u_i, v_j \rangle \in \{1, 3, 4\}$ for $i \ne j$. By Grolmusz's construction such families exist with $k = 2^{O(\sqrt{\log n \log \log n})}$.

Computations take place in the group ring $R = \mathbb{Z}_6[\gamma]/(\gamma^6 - 1)$, not in a field, so that $\gamma^{a}$ depends only on $a \bmod 6$. A field containing a primitive sixth root of unity has characteristic coprime to $6$ and would not preserve the mod-$6$ exponent arithmetic used below. The database is encoded as $F(z) = \sum_j x_j \gamma^{\langle z, v_j \rangle} \in R$ for $z \in \mathbb{Z}_6^k$, together with the exponent-weighted derivative $F^{(1)}(z) = \sum_j x_j\, v_j\, \gamma^{\langle z, v_j \rangle} \in R^k$ (Definition 4.1 of the source), in which the coordinates of $v_j \in \mathbb{Z}_6^k$ act on $R$ by integer multiplication.

The user sends $z$ to one server and $z + u_i$ to the other, for a uniform $z \in \mathbb{Z}_6^k$. Each point is individually uniform, which gives perfect privacy against each server. Each server returns $F$ and $F^{(1)}$ at its point, $O(k)$ elements of $R$. From $F(z)$, $F(z + u_i)$, $\langle u_i, F^{(1)}(z) \rangle$ and $\langle u_i, F^{(1)}(z+u_i) \rangle$, the user forms a fixed $R$-linear combination. In it, the contribution of each $j$ is $x_j \gamma^{\langle z, v_j\rangle}$ times a value depending only on $a_j = \langle u_i, v_j \rangle$. The combination is chosen as in §4 of the source so that this value vanishes for $a_j \in \{1, 3, 4\}$ and is a fixed nonzero element $w$ for $a_j = 0$. The result is therefore $x_i \gamma^{\langle z, v_i\rangle} w$, and since $\gamma^{\langle z, v_i \rangle} w \ne 0$, the user recovers $x_i$ by testing whether the result is zero.

Key unstated prerequisites needed before this node is ready for formalization:

- Matching-vector families over $\mathbb{Z}_m$ and Grolmusz's construction of large families over $\mathbb{Z}_6$ (no graph node currently states them).
- The group ring $\mathbb{Z}_6[\gamma]/(\gamma^6 - 1)$, the encoding $F$ and its exponent-weighted derivatives, and the zero-versus-nonzero reconstruction.
- Information-theoretic privacy for non-colluding servers.

## Depends on

- [Private information retrieval schemes](../../private-information-retrieval/pir-schemes.md)

## Proof depends on

- [Private information retrieval schemes](../../private-information-retrieval/pir-schemes.md)

## Sources

- Z. Dvir and S. Gopi, "2-server PIR with subpolynomial communication", *Journal of the ACM* 63(4) (2016), Article 39, [https://doi.org/10.1145/2968443](https://doi.org/10.1145/2968443) (main theorem; §2.1 (matching-vector families), Definition 4.1 and §4 (the group ring $\mathbb{Z}_6[\gamma]/(\gamma^6 - 1)$, derivatives and reconstruction)).
