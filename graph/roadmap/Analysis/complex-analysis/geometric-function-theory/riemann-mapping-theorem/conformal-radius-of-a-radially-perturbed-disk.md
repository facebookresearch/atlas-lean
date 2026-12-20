# Conformal radius of a radially perturbed disk

Let $h(\theta)=\sum_{|n|\le m}h_n e^{in\theta}$ be a fixed real trigonometric polynomial, with coefficients outside this range set to zero. For sufficiently small real $\epsilon$, let $D_\epsilon$ be the domain inside the radial graph $r=1+\epsilon h(\theta)$, and let $R_\epsilon=(\operatorname{area}(D_\epsilon)/\pi)^{1/2}$. Write $r_\epsilon(a)$ for the conformal radius of $D_\epsilon$ at $a$: it is the derivative modulus at zero of a biholomorphism from the unit disk onto $D_\epsilon$ taking zero to $a$. At the fixed origin,

$$
 \log\frac{R_\epsilon}{r_\epsilon(0)}=\epsilon^2\sum_{n\ne0}(1+|n|)|h_n|^2+O_h(|\epsilon|^3).
$$

There is a unique point $a_\epsilon$ of **global maximum** conformal radius. Its location and the optimized deficit satisfy

$$
 a_\epsilon=2\epsilon\overline{h_1}+O_h(\epsilon^2),\qquad
 \log\frac{R_\epsilon}{r_\epsilon(a_\epsilon)}=\epsilon^2\sum_{|n|\ge2}(1+|n|)|h_n|^2+O_h(|\epsilon|^3).
$$

The constants and smallness threshold may be chosen uniformly over real profiles of degree at most $m$ with $\sum_n|h_n|\le M$, depending only on $m,M$.

## Depends on

- [Open unit disc](unit-disk.md)
- [Biholomorphic maps between open sets of the plane](is-biholomorphic-on.md)
- [Riemann mapping theorem](riemann-mapping-normalized.md)

## Proof depends on

- [Dirichlet problem on a disc](../../../potential-theory/poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md)
- [Weak maximum principle for harmonic functions](../../../potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)
- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Automorphisms of the open unit disc](../unit-disc-automorphisms.md)
- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](../schwarz-pick-lemma/schwarz-lemma.md)

## Expansion

A good expansion links:

- A page defining the conformal radius of a simply connected proper open subset of $\mathbb C$ at a point, with its independence of the chosen biholomorphism, its formula $(1-|\phi(z)|^2)/|\phi'(z)|$ through a normalized Riemann map $\phi$, and its monotonicity under inclusion.
- A page stating that a biholomorphism from a bounded domain onto the unit disk has modulus tending to one at the boundary.
- A page for the existence of a holomorphic logarithm of a nonvanishing holomorphic function on a simply connected domain.
- A page for the area of a domain bounded by a continuous radial graph $r=\rho(\theta)$, equal to $\tfrac12\int_0^{2\pi}\rho^2\,d\theta$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §§6.4.1–6.4.2, (6.4.10) and (6.4.12), printed pp. 227–228, for the convention of trigonometric boundary modes on the unit circle and the harmonic disk modes matched to them.

The main result is derived here.
