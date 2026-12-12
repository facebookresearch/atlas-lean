# Baxter Solution for Sticky Hard Spheres

For hard spheres with an infinitely narrow, infinitely deep surface adhesion of stickiness $\tau$, the Percus-Yevick equation is solved in closed form: the contact parameter $\lambda$ is a root of an explicit quadratic, and the compressibility route has a gas-liquid critical point.

Let $\sigma>0$, $\rho>0$, $\eta=\pi\rho\sigma^3/6\in(0,1)$ and $\tau>0$. The adhesive hard-sphere model is the limit of square wells of width $\sigma-\sigma'$ and depth chosen so that the Boltzmann factor converges, as $\sigma'\uparrow\sigma$, to the distribution

$$
e(r)=\Theta(r-\sigma)+\frac{\sigma}{12\tau}\,\delta(r-\sigma),
$$

with $\Theta$ the Heaviside function. The Percus-Yevick closure in this limit reads $h(r)=-1$ for $r<\sigma$, $c(r)=0$ for $r>\sigma$, and the pair correlation function $g=1+h$ carries a contact term $\tfrac{\lambda\sigma}{12}\delta(r-\sigma)$ whose weight is fixed by the closure through $\lambda=y(\sigma)/\tau$, where $y$ is the cavity function.

**Theorem.** A solution of the Ornstein-Zernike equation with this closure exists if and only if the quadratic

$$
\frac{\eta}{12}\lambda^2-\Bigl(\tau+\frac{\eta}{1-\eta}\Bigr)\lambda+\frac{1+\eta/2}{(1-\eta)^2}=0
$$

has a real root; the physical solution uses the smaller root, the one that tends to $1/\tau$ as $\eta\to0$. With $\mu=\lambda\eta(1-\eta)$, the compressibility route gives

$$
\beta\Bigl(\frac{\partial p}{\partial\rho}\Bigr)_T=1-\rho\hat c(0)=\frac{(1+2\eta-\mu)^2}{(1-\eta)^4}.
$$

The spinodal $1+2\eta=\mu$ of this equation of state reaches its maximum in $\tau$ at the critical point

$$
\tau_c=\frac{2-\sqrt2}{6},\qquad \eta_c=\frac{3\sqrt2-4}{2}.
$$

## Context

Baxter's adhesive sphere is the simplest continuum fluid with both excluded volume and attraction that is exactly solvable in the Percus-Yevick approximation. It is widely used for colloids, micelles and protein solutions, and its critical point is a standard reference value.

## Depends on

None.

## Proof depends on

- [Baxter Wiener-Hopf Factorization of the Ornstein-Zernike Equation](baxter-ornstein-zernike-factorization.md)

## Expansion

Apply the Baxter factorization with range $R=\sigma$; the delta function at contact forces $Q$ to jump at $\sigma$ and the ansatz $Q(r)=\tfrac12 a(r^2-\sigma^2)+b\sigma(r-\sigma)+\lambda\sigma^2/12$ on $(0,\sigma)$. The core condition $h=-1$ yields $a=(1+2\eta-\mu)/(1-\eta)^2$ and $b=(\mu-3\eta)/(2(1-\eta)^2)$, while matching the contact weight produces the quadratic for $\lambda$. Then $\hat Q(0)=a$ gives the compressibility, and eliminating $\lambda$ on the spinodal gives $\tau$ as a function of $\eta$ whose maximum is at $(\eta_c,\tau_c)$. Prerequisites include the factorization theorem extended to distributional $c$ with a contact delta, the limit from square wells, and elementary calculus for the spinodal maximum.

## Sources

- [R. J. Baxter, Percus-Yevick equation for hard spheres with surface adhesion, J. Chem. Phys. 49 (1968) 2770-2774](https://doi.org/10.1063/1.1670482)
