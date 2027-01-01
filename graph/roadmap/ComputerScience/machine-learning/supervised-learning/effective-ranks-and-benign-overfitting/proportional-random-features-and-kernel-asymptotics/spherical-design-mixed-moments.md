# Mixed fourth moments of spherical harmonic design matrices

Let $d\ge 2$ and $n\ge 1$ be integers. Draw $x_1,\ldots,x_n$ independently from uniform probability measure $\mu_d$ on the sphere of radius $\sqrt d$ in $\mathbb R^d$. For each degree $k\ge 0$ fix a real orthonormal basis $(Y_{k,j})_{j=1}^{B(d,k)}$ of the degree-$k$ spherical harmonics in $L^2(\mu_d)$. Use the same sample in every design matrix

$$
A_k=(Y_{k,j}(x_i))_{1\le i\le n,\ 1\le j\le B(d,k)}.
$$

For all nonnegative integers $u,s,v$, the entrywise expectation over the sample satisfies

$$
\mathbb E[A_u^\top A_s A_s^\top A_v]=
\begin{cases}
0_{B(d,u)\times B(d,v)}, & u\ne v,\\
\big(nB(d,s)+n(n-1)\mathbf 1_{\{u=s\}}\big) I_{B(d,u)}, & u=v,
\end{cases}
$$

where $I_b$ denotes the $b\times b$ identity matrix and the indicator equals one if $u=s$ and zero otherwise.

## Depends on

- [Degree projections on the data sphere](data-sphere-degree-projections.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Addition formula on the data sphere](data-sphere-addition-formula.md)
- [Spherical harmonics on the round sphere](../../../../../Analysis/harmonic-analysis/spherical-harmonics/README.md)
- [Expectation of a product of independent functions factors](../../../../../Probability/laws-of-large-numbers/kolmogorov-s-three-series-theorem/three-series-theorem/integral-mul-of-indep-comp.md)

## Expansion

- The statement is Lemma 12 of arXiv:1904.12191v3 (§10.2, p. 56), an unrefereed preprint; the journal edition was not read. A settled source for the statement, or a refereed proof of it, is needed.

## Sources

- B. Ghorbani, S. Mei, T. Misiakiewicz and A. Montanari, *Linearized two-layers neural networks in high dimension*, arXiv:1904.12191v3 (2020), [§10.2, Lemma 12 and (141), p. 56](https://arxiv.org/pdf/1904.12191v3#page=56) for both cases as stated here (the lemma's statement) and for its proof, which splits the sum into the terms $i=j$ (addition formula, then orthonormality) and $i\ne j$ (independence, then orthonormality); [§§5.1–5.2, p. 20, orthogonality above (31) and (34)](https://arxiv.org/pdf/1904.12191v3#page=20) for the harmonic identities. Journal edition: [The Annals of Statistics 49(2) (2021), 1029–1054](https://doi.org/10.1214/20-AOS1990) (not read; unverified).
- F. Dai and Y. Xu, *Spherical Harmonics*, authors' chapter [arXiv:1304.2585v1 (2013), §1, Definition 1.1 and Theorem 1.2, p. 2](https://arxiv.org/pdf/1304.2585v1#page=2), for orthogonality between degrees on the unit sphere. Printed chapter in [*Approximation Theory and Harmonic Analysis on Spheres and Balls*, Springer (2013), pp. 1–27](https://doi.org/10.1007/978-1-4614-6660-4_1) (not read; unverified).
