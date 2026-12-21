# Strategy simulators for a coalition

Let $G,G'$ be iCGS over the same players $I$ and atoms $P$, and fix $A\subseteq I$. A strategy simulator for $A$ from $G$ to $G'$ assigns to every pair $(h,h')\in H_G\times H_{G'}$ a map

$$
F_{h,h'}:\operatorname{PStr}^G_A(C_A^G(h))\longrightarrow
\operatorname{PStr}^{G'}_A(C_A^{G'}(h')).
$$

The map depends only on the two common knowledge neighbourhoods: for any further pair $(k,k')$, if $C_A^G(h)=C_A^G(k)$ and $C_A^{G'}(h')=C_A^{G'}(k')$, then $F_{h,h'}=F_{k,k'}$.

## Depends on

- [Concurrent games with imperfect information and protocols](imperfect-information-concurrent-games.md)
- [Common knowledge on histories with perfect recall](common-knowledge-of-histories.md)
- [Partial coalition strategies and their successors](partial-coalition-strategies.md)

## Proof depends on

None.

## Sources

- F. Belardinelli, C. Dima, V. Malvone and F. Tiplea, *A Hennessy-Milner Theorem for ATL with Imperfect Information*, Proceedings of the 35th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2020), pp. 181–194, [doi:10.1145/3373718.3394784](https://doi.org/10.1145/3373718.3394784) (not read; unverified).
- Locators from [arXiv:2006.15000v1](https://arxiv.org/pdf/2006.15000v1) (2020), which was read: §3, Definition 5 and equation (1), PDF p. 8.
