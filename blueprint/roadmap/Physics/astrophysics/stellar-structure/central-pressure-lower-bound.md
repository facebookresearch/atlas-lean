# Lower bound on the central pressure of a star

Any spherical star of mass $M$ and radius $R$ in hydrostatic equilibrium has central pressure greater than $GM^2/(8\pi R^4)$, whatever its density profile.

Let $R > 0$ and let $\rho : [0, R] \to [0, \infty)$ be continuous with mass function $m(r) = \int_0^r 4\pi s^2\rho(s)\,ds$ and total mass $M = m(R) > 0$. Let the pressure $P : [0, R] \to \mathbb R$ be continuously differentiable, with $P(R) = 0$ and hydrostatic equilibrium

$$
\frac{dP}{dr} = -\frac{G\,m(r)\,\rho(r)}{r^2}, \qquad 0 < r \le R,
$$

where $G > 0$ is the gravitational constant.

**Theorem.** The central pressure satisfies

$$
P(0) > \frac{GM^2}{8\pi R^4}.
$$

The bound uses no equation of state and no monotonicity of $\rho$. For the Sun, Pols gives $P_c > 4.4 \times 10^{14}\ \mathrm{dyn\,cm^{-2}}$ immediately after Eq. (2.16). Strictness needs $M > 0$; continuity of $\rho$ at the centre makes $m(r)^2/r^4 \to 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Let $\Psi(r) = P(r) + G\,m(r)^2/(8\pi r^4)$ for $0 < r \le R$. Using $dm/dr = 4\pi r^2\rho$ and hydrostatic equilibrium,

$$
\frac{d\Psi}{dr} = -\frac{G\,m(r)^2}{2\pi r^5} \le 0,
$$

with strict inequality wherever $m(r) > 0$, which holds on a subinterval reaching $R$ since $M > 0$. Hence $\Psi$ decreases strictly overall. Since $\rho$ is bounded near $0$, $m(r) \le \frac{4\pi}{3}\rho_{\max} r^3$, so $\Psi(r) \to P(0)$ as $r \to 0^+$, while $\Psi(R) = GM^2/(8\pi R^4)$.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), Section 2.2, Eqs. (2.15)–(2.16).
- Queen's University Belfast, PHY412 *Stellar Structure and Evolution*, [lecture list](https://star.pst.qub.ac.uk/~sjs/teaching/stellarevol/index.html), Lecture 3: the minimum value for the central pressure of a star.
