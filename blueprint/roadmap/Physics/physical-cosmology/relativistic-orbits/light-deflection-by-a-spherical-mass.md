# Deflection of light by a spherical mass

A light ray passing a Schwarzschild mass $M$ with impact parameter $b>3\sqrt3\,M$ follows $u''+u = 3Mu^2$ and is turned between its asymptotic directions by $\alpha = 4M/b + \tfrac{15\pi}{4}(M/b)^2 + O((M/b)^3)$; in SI units the first-order deflection is $4GM/(c^2b)$.

Work in geometric units on the exterior of the [Schwarzschild metric](../black-holes/schwarzschild-metric.md). Let $\lambda\mapsto(t,r,\pi/2,\varphi)$ be an affinely parametrized null geodesic, so that $E = (1-2M/r)\dot t$ and $L = r^2\dot\varphi$ are constant, with $L\ne0$ and impact parameter $b = |L/E|$. Then $u = 1/r$ satisfies

$$\left(\frac{du}{d\varphi}\right)^2 = \frac1{b^2} - u^2 + 2Mu^3,\qquad \frac{d^2u}{d\varphi^2} + u = 3Mu^2.$$

If $b>3\sqrt3\,M$, a ray arriving from $r = \infty$ reaches a closest approach $u_0$, the smallest positive root of $1/b^2-u^2+2Mu^3$, and returns to infinity; the total change of $\varphi$ has absolute value $\pi+\alpha$ (it is $-(\pi+\alpha)$ when $L<0$) with

$$\alpha = 2\int_0^{u_0}\frac{du}{\sqrt{b^{-2}-u^2+2Mu^3}} - \pi = \frac{4M}{b} + \frac{15\pi}{4}\frac{M^2}{b^2} + O\left(\frac{M^3}{b^3}\right).$$

**Split of the first-order term.** In isotropic coordinates the weak-field metric is $-(1-2U)\,dt^2 + (1+2\gamma U)\,|d\mathbf x|^2$ with $U = M/|\mathbf x|$, and the first-order deflection is $2(1+\gamma)M/b$; general relativity has $\gamma = 1$. The part $2M/b$ comes from $g_{tt}$ alone and is what a varying-light-speed argument based on the equivalence principle produces; the other $2M/b$ comes from the spatial curvature $g_{ij}$. This split depends on the coordinates; only the total angle between the asymptotic directions is invariant.

**Scope.** The exterior metric applies only if the ray stays outside the body, so for the Sun $b\ge R_\odot$; a straight-line path through a point mass is not the physical situation. Lensing by galaxies and clusters uses the same first-order law integrated over an extended, projected mass distribution in a thin-lens model, which is a different statement.

## Depends on

- [Schwarzschild metric](../black-holes/schwarzschild-metric.md)

## Proof depends on

- [Schwarzschild metric](../black-holes/schwarzschild-metric.md)

## Expansion

A good expansion of this node first states, as pages of their own, affinely parametrized null geodesics, the conservation of $g(K,\dot\gamma)$ for Killing fields, and the asymptotics of the deflection integral. A good expansion states (1) the null normalization $g(\dot\gamma,\dot\gamma) = 0$, which gives the first-order equation with $du/d\varphi = -\dot r/L$; (2) the turning-point condition: $u^2-2Mu^3$ has maximum $1/(27M^2)$ at $u = 1/(3M)$, so a positive root exists iff $b\ge3\sqrt3\,M$; at equality it is the double root $u = 1/(3M)$, the unstable circular orbit, which an incoming ray only approaches, and the strict inequality $b>3\sqrt3\,M$ makes the smallest positive root simple, an ordinary turning point; (3) the expansion of the integral in $M/b$, by substituting $u = u_0\sin s$ and expanding $u_0 = 1/b + M/b^2 + O(M^2/b^3)$; (4) the isotropic-coordinate form of the weak field and the $\gamma$-dependent integral along the unperturbed straight line.

## Sources

- A. Einstein, Die Grundlage der allgemeinen Relativitätstheorie, *Annalen der Physik* 354 (1916) 769–822, [doi:10.1002/andp.19163540702](https://doi.org/10.1002/andp.19163540702).
- S. M. Carroll, Lecture Notes on General Relativity (1997), [arXiv:gr-qc/9712019v1](https://arxiv.org/abs/gr-qc/9712019v1), chapter on the Schwarzschild solution.
- C. R. Keeton and A. O. Petters, Formalism for testing theories of gravity using lensing by compact objects: static, spherically symmetric black holes, *Physical Review D* 72 (2005) 104006, [arXiv:gr-qc/0511019v1](https://arxiv.org/abs/gr-qc/0511019v1), Eq. (20) (exact bending integral) and Eqs. (24)–(25) (series with $A_1 = 4$, $A_2 = 15\pi/4$), [doi:10.1103/PhysRevD.72.104006](https://doi.org/10.1103/PhysRevD.72.104006).
- C. M. Will, The Confrontation between General Relativity and Experiment, *Living Reviews in Relativity* 17 (2014) 4, [arXiv:1403.7377v1](https://arxiv.org/abs/1403.7377v1), §4.1.1, Eqs. (59)–(60): the deflection $\tfrac12(1+\gamma)\,4M/d$, and the remark that an equivalence-principle derivation (Einstein 1911) gives only the "1/2" part, [doi:10.12942/lrr-2014-4](https://doi.org/10.12942/lrr-2014-4).
- D. Tong, [*General Relativity*](https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf), Cambridge Part III lecture notes (2019), §1.3.5: null geodesics of the Schwarzschild metric and the photon sphere.
