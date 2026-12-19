# Rademacher average on contrastive triples

Fix a sample $S=((x_j,x_j^+,x_j^-))_{j=1}^M$ of $M\ge1$ triples and a nonempty class $\mathcal F$ of representations into $\mathbb R^d$ with a common norm bound. Form $f|_S\in\mathbb R^{3dM}$ by concatenating $f(x_j),f(x_j^+),f(x_j^-)$ in sample order. For a vector $\sigma$ of $3dM$ independent uniform signs in $\{-1,1\}$, define

$$
\mathcal R_S(\mathcal F)=
\mathbb E_\sigma\left[\sup_{f\in\mathcal F}\langle\sigma,f|_S\rangle\right].
$$

This average has no division by the sample size or the number of coordinates.

## Depends on

- [Latent classes for contrastive sampling](contrastive-latent-classes.md)
- [Contrastive loss with one negative sample](contrastive-one-negative-loss.md)
- [Product Rademacher distribution](../../../../Analysis/banach-spaces/geometry-of-banach-spaces/rademacher-type-and-cotype/rademacher-product-distribution.md)

## Proof depends on

None.

## Sources

- N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, [*A Theoretical Analysis of Contrastive Unsupervised Representation Learning*](https://proceedings.mlr.press/v97/saunshi19a.html), ICML 2019, PMLR 97, §4.1, restriction to the sample and Rademacher average before Theorem 4.1.
