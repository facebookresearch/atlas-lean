# Seip’s product for a perturbed square lattice

Fix $\beta>0$ and let $\lambda_{mn}=\sqrt{\pi/\beta}(m+in)$ for $(m,n)\in\mathbb Z^2$, so the square lattice has Beurling density $\beta/\pi$. Let $\Gamma=\{z_{mn}:(m,n)\in\mathbb Z^2\}$ be indexed without repetitions. Assume that some $q,Q>0$ satisfy $|z_{mn}-z_{kl}|\ge q$ whenever $(m,n)\ne(k,l)$ and $|z_{mn}-\lambda_{mn}|\le Q$ for every $(m,n)\in\mathbb Z^2$. Use an indexing in which $z_{00}$ is a nearest point of $\Gamma$ to $0$, choosing one if there is a tie. Define the associated product by

$$
g(z)=(z-z_{00})\lim_{N\to\infty}\prod_{0<\max(|m|,|n|)\le N}\left(1-\frac{z}{z_{mn}}\right)\exp\left(\frac{z}{z_{mn}}+\frac{z^2}{2\lambda_{mn}^2}\right),\qquad z\in\mathbb C.
$$

The finite products are over integer pairs, with $N$ a positive integer. The omission of $(0,0)$ keeps both denominators nonzero, including when $0\in\Gamma$.

## Depends on

- [Beurling density in phase space](beurling-density-in-phase-space.md)

## Proof depends on

None.

## Sources

- K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space*, Bull. Amer. Math. Soc. (N.S.) 26 (1992), 322–328, arXiv:math/9204238v1, §3, arXiv p. 5, equation (2) and the preceding definition of uniform closeness.
