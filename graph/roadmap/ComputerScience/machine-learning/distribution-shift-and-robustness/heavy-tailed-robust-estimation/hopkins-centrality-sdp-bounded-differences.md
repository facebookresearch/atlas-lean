# Single-block stability of the centrality SDP

Let $d,k\ge 1$ be integers, let $x,Z_1,\ldots,Z_k\in\mathbb{R}^d$, and let $r\ge 0$. Write $V(Z_1,\ldots,Z_k;x,r)$ for the optimum value of Hopkins' centrality SDP with center $x$ and radius $r$, using the same constraints also at $r=0$. For every $i\in\{1,\ldots,k\}$ and every replacement vector $Z_i'\in\mathbb{R}^d$, the optimum satisfies

$$
\left|V(Z_1,\ldots,Z_k;x,r)-V(Z_1,\ldots,Z_{i-1},Z_i',Z_{i+1},\ldots,Z_k;x,r)\right|\le \frac{1}{k}.
$$

## Depends on

- [Hopkins' degree-2 centrality SDP and certifiable centrality](hopkins-sos-sdp-robust-mean-relaxation.md)

## Proof depends on

None.

## Sources

- S. B. Hopkins, "Mean estimation with sub-Gaussian rates in polynomial time", The Annals of Statistics 48(2) (2020), 1193–1213, doi:10.1214/19-AOS1843, arXiv:1809.07425v4, Lemma 2.13 and its proof in Appendix A.
