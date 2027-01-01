# Discrete Fréchet distance with simultaneous steps

Let $p = (p_1, \dots, p_n)$ and $q = (q_1, \dots, q_m)$ be sequences of points in $\mathbb R^d$ with $n, m \ge 1$. A *walk* is a sequence of index pairs $(i_0, j_0), \dots, (i_K, j_K)$ with $(i_0, j_0) = (1, 1)$, $(i_K, j_K) = (n, m)$ and $(i_{k+1} - i_k, j_{k+1} - j_k) \in \{(1, 0), (0, 1), (1, 1)\}$ for every $k \lt K$. The *discrete Fréchet distance with simultaneous steps* of $p$ and $q$ is

$$
d_{dF}(p, q) = \min_{\text{walks}} \, \max_{0 \le k \le K} \|p_{i_k} - q_{j_k}\|,
$$

the minimum over the finitely many walks, with $\|\cdot\|$ the Euclidean norm. Unlike the walks of the [discrete Fréchet distance](../discrete-frechet-distance.md) of the parent folder, a step here may advance on both sequences at once.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic algorithms unless SETH fails*, in *2014 IEEE 55th Annual Symposium on Foundations of Computer Science (FOCS 2014)*, pp. 661–670, doi:10.1109/FOCS.2014.76 (not read; unverified), read in arXiv:1404.1448v2, the same author's text under the same title, whose page numbers are used: the discrete Fréchet distance (§2, p. 6). <https://arxiv.org/abs/1404.1448v2>
