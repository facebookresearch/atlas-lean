# Closed form of the Laplace transform of the coalescent time of the whole population

Let $T_\infty=\sum_{k\ge2}T_k$ be the [time to the most recent common ancestor of the whole population](time-to-the-most-recent-common-ancestor-of-the-w.md) in Kingman's coalescent, with independent $T_k\sim\operatorname{Exp}\binom k2$. Then for all real $s>-1$ with $s\ne0$

$$
\mathbb E\bigl[e^{-sT_\infty}\bigr]=\frac{2\pi s}{\cos\bigl(\frac\pi2\sqrt{1-8s}\bigr)},
$$

where for $s>\frac18$ the denominator is read as $\cosh\bigl(\frac\pi2\sqrt{8s-1}\bigr)$. The right-hand side tends to $1$ for $s\to0$ and to $\infty$ for $s\downarrow-1$, and

$$
\mathbb E\bigl[e^{-sT_\infty}\bigr]\sim4\pi s\,e^{-\pi\sqrt{2s}}\qquad(s\to\infty).
$$

## Depends on

- [Time to the most recent common ancestor of the whole population under Kingman’s coalescent](time-to-the-most-recent-common-ancestor-of-the-w.md)

## Proof depends on

- [Laplace transform of the time to the most recent common ancestor in Kingman's coalescent](tmrca-laplace-transform.md), for the infinite product
- [Finite sine products converge at every complex argument](../../../Analysis/sequences-and-series/trigonometric-and-harmonic-series/euler-s-infinite-product-for-the-sine/finite-sine-products-converge-at-every-complex-a.md)

## Expansion

A good expansion adds the density of $T_\infty$ as a series, from the residues of the closed form at its poles $s=-\binom k2$, $k\ge2$.

## Sources

- The statement and its proof are derived here.
