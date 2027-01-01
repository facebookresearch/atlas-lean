# Integer-power product integral for perturbed Gaussian mixtures

**Lemma (Bennett–Carbery–Tao, Section 4, proof of Proposition 4.1).** Let $f_1,\ldots,f_n$ be [perturbed Gaussian mixtures](perturbed-gaussian-mixtures.md) on $\mathbb R^d$ with measures $\mu_j$ on the matrix–velocity spaces $\Omega_j$. Fix positive integers $p_1,\ldots,p_n$ and a time $t\geq 0$. On the product space $\Omega^p=\prod_{j=1}^n\Omega_j^{p_j}$, write $\omega=((A_{j,k},v_{j,k}))_{j,k}$ for an array with $(A_{j,k},v_{j,k})\in\Omega_j$ for $1\leq k\leq p_j$. Let $\lambda_p=\bigotimes_{j=1}^n\mu_j^{\otimes p_j}$ be the product measure. Then

$$
\int_{\mathbb R^d}\prod_{j=1}^n f_j(t,x)^{p_j}\,dx
=
\int_{\mathbb R^d}\int_{\Omega^p}
\exp\!\left(-\pi\sum_{j=1}^n\sum_{k=1}^{p_j}
\langle A_{j,k}(x-tv_{j,k}),x-tv_{j,k}\rangle\right)
\,d\lambda_p(\omega)\,dx,
$$

where $dx$ is Lebesgue measure and $\langle\cdot,\cdot\rangle$ is the Euclidean inner product. Both sides are integrals of nonnegative functions with values in $[0,+\infty]$, and they can be infinite: if every $M_j$ is zero and every $\mu_j$ is a unit atom at $(A,v)=(0,0)$, the integrands in $x$ are constantly one.

## Depends on

- [Perturbed Gaussian mixtures](perturbed-gaussian-mixtures.md)

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, proof of Proposition 4.1, p. 278, the unnumbered expansion of $Q_p(t)$ preceding equation (27). [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
