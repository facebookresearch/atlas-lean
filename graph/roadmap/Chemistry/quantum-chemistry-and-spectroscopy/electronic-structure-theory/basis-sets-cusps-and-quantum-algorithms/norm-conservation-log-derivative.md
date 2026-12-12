# Norm-Conservation Logarithmic-Derivative Identity

For the regular solution of the radial Schrodinger equation, the energy derivative of the logarithmic derivative at radius $R$ equals $-2$ times the norm inside $R$ divided by the squared radial function, so equal norms within $r_c$ give matching scattering properties to first order in energy.

Fix $l\in\{0,1,2,\dots\}$ and a real potential $V$ continuous on $(0,\infty)$ with $rV(r)$ bounded near $0$. In Hartree units, for real $\varepsilon$ let $u(r,\varepsilon)$ be the regular solution of

$$
u''(r)=\Bigl(2\bigl(V(r)-\varepsilon\bigr)+\frac{l(l+1)}{r^2}\Bigr)u(r),\qquad \lim_{r\to0^+}\frac{u(r,\varepsilon)}{r^{l+1}}=1 ,
$$

and put $\phi=u/r$, the radial wavefunction. Let $R>0$ with $u(R,\varepsilon)\ne0$. Then $u$ and $\partial_ru$ are continuously differentiable in $\varepsilon$, and

$$
-\frac12\Bigl[(r\phi)^2\,\frac{\partial}{\partial\varepsilon}\frac{d\ln\phi}{dr}\Bigr]_{r=R}=\int_0^R|\phi(r)|^2\,r^2\,dr .
$$

Consequence. Let $\tilde V$ be a second such potential with regular solution $\tilde u$, fix $r_c>0$ and a reference energy $\varepsilon_0$, and suppose $\tilde u(\cdot,\varepsilon_0)=\kappa\,u(\cdot,\varepsilon_0)$ on $[r_c,\infty)$ for a constant $\kappa\ne0$, with $u(r_c,\varepsilon_0)\ne0$ and

$$
\int_0^{r_c}\tilde u(r,\varepsilon_0)^2\,dr=\kappa^2\int_0^{r_c}u(r,\varepsilon_0)^2\,dr .
$$

Then the logarithmic derivatives of $\tilde\phi$ and $\phi$ at $r_c$ agree at $\varepsilon_0$ together with their first $\varepsilon$-derivatives at $\varepsilon_0$; if moreover $\tilde V=V$ on $[r_c,\infty)$, the same holds at every $r\ge r_c$ where $u(r,\varepsilon_0)\ne0$.

## Context

This identity is the reason norm-conserving pseudopotentials are transferable: matching the enclosed charge matches the energy dependence of scattering at the core radius. It underlies most plane-wave electronic-structure calculations.

## Depends on

None.

## Proof depends on

None.

## Expansion

Let $W=u\,\partial_\varepsilon u'-u'\,\partial_\varepsilon u$. Differentiating the radial equation in $\varepsilon$ gives $W'=u\,\partial_\varepsilon u''-u''\,\partial_\varepsilon u=-2u^2$, and the energy-independent normalization at the origin gives $W(r)\to0$ as $r\to0^+$, so $W(R)=-2\int_0^Ru^2\,dr$. Since $d\ln\phi/dr=u'/u-1/r$, its $\varepsilon$-derivative is $W/u^2$, which yields the identity. For the consequence, the hypotheses give equal $u'/u$ at $r_c$ and, by the identity, equal energy derivatives; the Riccati equation for the logarithmic derivative propagates this agreement outward when the potentials coincide. Prerequisites are existence and differentiable parameter dependence of regular solutions of a singular linear ODE at the origin (Frobenius-type asymptotics with $rV$ bounded) and the Wronskian computation.

## Sources

- D. R. Hamann, M. Schluter and C. Chiang, Norm-conserving pseudopotentials, Phys. Rev. Lett. 43 (1979) 1494-1497. [doi:10.1103/PhysRevLett.43.1494](https://doi.org/10.1103/PhysRevLett.43.1494)
