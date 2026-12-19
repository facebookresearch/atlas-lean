# Cramer's rule for first derivatives of an implicit graph

**Lemma (Pemantle, Wilson and Melczer, §8.4.1, proof of Lemma 8.21).** Let $1\le s<d$, and let $H_1,\ldots,H_s$ be holomorphic near a common zero $w\in\mathbb C^d$. Suppose the matrix $M=(\partial_{z_k}H_a(w))_{1\le a,k\le s}$ is invertible. Write $\widehat z=(z_{s+1},\ldots,z_d)$ and $\widehat w=(w_{s+1},\ldots,w_d)$. Let $g_1,\ldots,g_s$ be the local holomorphic implicit functions, so that $g_k(\widehat w)=w_k$ and $H_a(g_1(\widehat z),\ldots,g_s(\widehat z),\widehat z)=0$ for every $a$.

For $s<j\le d$, let $M_k^{(j)}$ be $M$ with column $k$ replaced by the column $(\partial_{z_j}H_a(w))_{a=1}^s$. Then, for $1\le k\le s$,

$$
\partial_{z_j}g_k(\widehat w)=-\frac{\det M_k^{(j)}}{\det M}.
$$

Differentiating the defining identities in $z_j$ gives the linear system with coefficient matrix $M$ and right-hand side $-(\partial_{z_j}H_a(w))_{a=1}^s$. Cramer's rule gives the displayed quotient.

## Depends on

- [Implicit function theorem](implicit-function-theorem.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §8.4.1, printed p. 254 for the implicit graph and printed p. 255, proof of Lemma 8.21, for the linear system and determinant formula. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
