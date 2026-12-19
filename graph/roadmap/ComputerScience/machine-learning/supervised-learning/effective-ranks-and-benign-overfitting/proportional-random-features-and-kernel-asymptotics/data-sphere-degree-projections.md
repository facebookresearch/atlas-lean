# Degree projections on the data sphere

For an integer $d\ge 2$, let $S_d=\{x\in\mathbb R^d:\|x\|_2=\sqrt d\}$ and let $\mu_d$ be uniform probability measure on $S_d$. Use real $L^2(\mu_d)$ with inner product $\langle f,g\rangle_2=\int_{S_d}fg\,d\mu_d$.

For each integer $k\ge 0$, let $V_{d,k}$ consist of the restrictions to $S_d$ of real homogeneous polynomials of degree $k$ annihilated by the Laplacian $\sum_{r=1}^d\partial_r^2$. Write $B(d,k)=\dim V_{d,k}$ and choose an orthonormal basis $(Y_{k,j})_{j=1}^{B(d,k)}$ of this space. In degree zero take the constant function $1$.

The orthogonal projection onto degree $k$ and the cutoffs at an integer $\ell\ge 0$ are

$$
P_k f=\sum_{j=1}^{B(d,k)}\langle f,Y_{k,j}\rangle_2Y_{k,j},\qquad
P_{\le\ell} f=\sum_{k=0}^\ell P_k f,\qquad
P_{>\ell}f=f-P_{\le\ell}f.
$$

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Laplacian on real polynomials](../../../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/laplacian.md)
- [Spherical harmonics on the round sphere](../../../../../Analysis/harmonic-analysis/spherical-harmonics/README.md)

## Proof depends on

None.

## Sources

- B. Ghorbani, S. Mei, T. Misiakiewicz and A. Montanari, *Linearized two-layers neural networks in high dimension*, [arXiv:1904.12191v3 (2020), §5.1, pp. 19–20, (28)–(31) and the line after (31)](https://arxiv.org/pdf/1904.12191v3#page=19), for the radius, measure, harmonic spaces and cutoffs. Journal edition: [The Annals of Statistics 49(2) (2021), 1029–1054](https://doi.org/10.1214/20-AOS1990) (not read; unverified).
- F. Bach, *Breaking the Curse of Dimensionality with Convex Neural Networks*, [Journal of Machine Learning Research 18 (2017), Appendix D.1, pp. 40–41](https://jmlr.org/papers/volume18/14-546/14-546.pdf#page=40), for the constant basis element and the projection convention on the unit sphere.
