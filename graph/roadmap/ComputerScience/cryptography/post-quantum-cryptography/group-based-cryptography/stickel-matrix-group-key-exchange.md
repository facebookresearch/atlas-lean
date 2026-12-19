# Stickel's non-abelian matrix-group key-exchange protocol

Stickel's key-exchange protocol operates in a non-abelian finite matrix group $\mathrm{GL}_d(\mathbb{F}_q)$ using two public non-commuting matrices $a, b$ and a public matrix $w$, with parties exchanging two-sided power products $a^r w b^s$ to agree on $a^{r+r'} w b^{s+s'}$.

Let $G$ be a non-abelian finite group embedded in a matrix algebra $M_d(\mathbb{F}_q)$ (originally $G = \mathrm{GL}_d(\mathbb{F}_q)$), and choose public matrices $a, b \in G$ that do **not** commute ($a b \neq b a$) of large multiplicative orders $N_a, N_b$, together with a public invertible matrix $w \in G$.

1. Alice chooses secret integers $0 < r < N_a$, $0 < s < N_b$, and sends $u = a^r w b^s \in G$.
2. Bob chooses secret integers $0 < r' < N_a$, $0 < s' < N_b$, and sends $v = a^{r'} w b^{s'} \in G$.
3. Alice computes $K_A = a^r v b^s$ and Bob computes $K_B = a^{r'} u b^{s'}$.

Because powers of $a$ commute with powers of $a$ and powers of $b$ commute with powers of $b$, both parties obtain the identical shared matrix

$$
K_A = a^r (a^{r'} w b^{s'}) b^s = a^{r + r'} w b^{s + s'} = a^{r'} (a^r w b^s) b^{s'} = K_B.
$$

## Depends on

- [Non-abelian Diffie–Hellman conjugacy and decomposition problems](non-abelian-dh-and-decomposition-problems.md)

## Proof depends on

None.

## Sources

- E. Stickel, "A New Method for Exchanging Secret Keys", *Third International Conference on Information Technology and Applications (ICITA 2005)*, IEEE, 2005, Vol. 2, pp. 426–430 ([DOI 10.1109/ICITA.2005.33](https://doi.org/10.1109/ICITA.2005.33)).
- V. Shpilrain, "Cryptanalysis of Stickel's Key Exchange Scheme", *Computer Science – Theory and Applications (CSR 2008)*, LNCS 5010, Springer, 2008, Section 2 ([DOI 10.1007/978-3-540-79709-8_29](https://doi.org/10.1007/978-3-540-79709-8_29)).
