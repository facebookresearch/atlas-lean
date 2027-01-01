# Addition formula on the data sphere

Let $d\ge 2$ and $k\ge 0$ be integers. Use uniform probability measure on $S_d=\{x\in\mathbb R^d:\|x\|_2=\sqrt d\}$ and any real orthonormal basis $(Y_{k,j})_{j=1}^{B(d,k)}$ of the degree-$k$ spherical harmonics. For the Gegenbauer polynomial with $Q_k^{(d)}(d)=1$, every $x,z\in S_d$ satisfy

$$
\sum_{j=1}^{B(d,k)} Y_{k,j}(x)Y_{k,j}(z)
=B(d,k)\,Q_k^{(d)}(\langle x,z\rangle).
$$

In particular, the sum of the squared basis values at each $x$ is $B(d,k)$.

## Depends on

- [Degree projections on the data sphere](data-sphere-degree-projections.md)
- [Gegenbauer coefficients of a spherical kernel](spherical-kernel-coefficients.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Riesz representation theorem for Hilbert spaces](../../../../../Analysis/hilbert-spaces/riesz-representation-hilbert.md)
- [Laplacian on real polynomials](../../../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/laplacian.md)

## Sources

- B. Ghorbani, S. Mei, T. Misiakiewicz and A. Montanari, *Linearized two-layers neural networks in high dimension*, arXiv:1904.12191v3 (2020), [§5.2, (32) and (34)](https://arxiv.org/pdf/1904.12191v3#page=20) for the formula on $S_d$; [§10.2, proof of Lemma 11, p. 56](https://arxiv.org/pdf/1904.12191v3#page=56) for the diagonal. Journal edition: [The Annals of Statistics 49(2) (2021), 1029–1054](https://doi.org/10.1214/20-AOS1990) (not read; unverified).
- S. Axler, P. Bourdon and W. Ramey, [*Harmonic Function Theory*, 2nd ed., Springer (2001), authors' copy dated 17 July 2020, pp. 94–96, Proposition 5.27(d) and (5.28)](https://axler.net/HFT.pdf#page=100), for the diagonal identity on the unit sphere in any dimension $d\ge 2$.
- F. Dai and Y. Xu, *Spherical Harmonics*, authors' chapter [arXiv:1304.2585v1 (2013), §2, Definition 2.2, Lemma 2.3, Theorem 2.6, (2.8) and Corollary 2.7](https://arxiv.org/pdf/1304.2585v1#page=6) for the proof on the unit sphere in dimension $d\ge 3$; [§6.1, p. 16](https://arxiv.org/pdf/1304.2585v1#page=16) for the circle. Printed chapter in [*Approximation Theory and Harmonic Analysis on Spheres and Balls*, Springer (2013), pp. 1–27](https://doi.org/10.1007/978-1-4614-6660-4_1) (not read; unverified).
- F. Bach, *Breaking the Curse of Dimensionality with Convex Neural Networks*, [Journal of Machine Learning Research 18 (2017), Appendix D.1, p. 40](https://jmlr.org/papers/volume18/14-546/14-546.pdf#page=40), for the probability normalization, including degree zero and the circle.
