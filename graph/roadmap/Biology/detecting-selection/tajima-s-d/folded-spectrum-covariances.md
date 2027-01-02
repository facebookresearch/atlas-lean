# Covariances of the folded frequency classes

In the standard neutral model for a locus with scaled mutation rate $\theta$, take a
sample of $n\ge 2$ sequences. Let $\xi_k$ count sites with $k$ derived copies,
$1\le k<n$. Use the neutral covariances
$\operatorname{Cov}(\xi_k,\xi_\ell)=\mathbf 1_{k=\ell}\theta/k+\sigma_{k\ell}\theta^2$,
where $\sigma$ is Fu's matrix and $\mathbf 1$ denotes an indicator.
For $1\le i,j\le\lfloor n/2\rfloor$, set

$$
d_i=1+\mathbf 1_{2i=n},\qquad
\eta_i=\frac{\xi_i+\xi_{n-i}}{d_i},\qquad
\phi_i=\frac{n}{d_i\,i(n-i)}.
$$

Then

$$
\operatorname{Cov}(\eta_i,\eta_j)
=\mathbf 1_{i=j}\,\phi_i\theta+\rho_{ij}\theta^2,
\qquad
\rho_{ij}=\frac{\sigma_{ij}+\sigma_{i,n-j}+\sigma_{n-i,j}+\sigma_{n-i,n-j}}{d_i d_j}.
$$

This includes the variance at $i=j$, with $d_i d_j=4$ at the midpoint of an even sample.

## Depends on

- [Folded site frequency spectrum](../../coalescent-theory/site-frequency-spectrum/expected-site-frequency-spectrum/folded-count.md)
- [Fu's covariance matrix](../../coalescent-theory/site-frequency-spectrum/fu-s-covariances-of-the-site-frequency-spectrum/fu-sigma.md)

## Proof depends on

- [Fu's covariance of the site frequency spectrum](../../coalescent-theory/site-frequency-spectrum/fu-s-branch-length-covariances-for-every-sample/covariance-count-kingman-eq-fu-sigma.md)
- [Symmetry of Fu's covariance matrix](../../coalescent-theory/site-frequency-spectrum/fu-s-covariances-of-the-site-frequency-spectrum/fu-sigma-comm.md)

## Sources

- G. Achaz, *Frequency spectrum neutrality tests: one for all and all for one*, Genetics 183 (2009), 249–258, [author manuscript of 21 July 2009](https://smile.cnrs.fr/people/achaz/achaz_hdr.pdf#page=117), pp. 5 and 7, Eqs. (3)–(4), (10)–(12) and the formulas for $\phi_i$, $\rho_{ii}$ and $\rho_{ij}$ following (12).
