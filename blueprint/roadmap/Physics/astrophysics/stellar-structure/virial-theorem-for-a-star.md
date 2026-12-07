# Virial theorem for a star in hydrostatic equilibrium

For a spherical star in hydrostatic equilibrium with zero surface pressure, three times the volume integral of the pressure equals minus the gravitational energy; for a gas with $P = (\gamma - 1)\rho u$ the star is bound exactly when $\gamma > 4/3$.

Let $\rho$, $m$, $M > 0$, $R$ and $P$ be as in the [lower bound on the central pressure](central-pressure-lower-bound.md): continuous density, mass function $m$, $P(R) = 0$ and $dP/dr = -Gm\rho/r^2$. Define the gravitational energy and the pressure integral

$$
E_{\mathrm{gr}} = -\int_0^R \frac{G\,m(r)}{r}\,4\pi r^2\rho(r)\,dr, \qquad \int_V P\,dV = \int_0^R 4\pi r^2 P(r)\,dr.
$$

**Theorem.**

1. $3\displaystyle\int_V P\,dV = -E_{\mathrm{gr}}$, and $E_{\mathrm{gr}} < 0$.
2. If moreover the specific internal energy is $u = P/((\gamma - 1)\rho)$ with a constant $\gamma > 1$, so that $E_{\mathrm{int}} = \int_V \rho u\,dV$, then

    $$
    E_{\mathrm{int}} = -\frac{E_{\mathrm{gr}}}{3(\gamma - 1)}, \qquad E_{\mathrm{int}} + E_{\mathrm{gr}} = \frac{3\gamma - 4}{3(\gamma - 1)}\,E_{\mathrm{gr}};
    $$

    the total energy is negative if and only if $\gamma > 4/3$, and zero for $\gamma = 4/3$.

3. For a monatomic ideal gas ($\gamma = 5/3$), $E_{\mathrm{int}} = -E_{\mathrm{gr}}/2$ and the total energy is $E_{\mathrm{gr}}/2$.

For a monatomic ideal-gas star that contracts quasi-statically, part 3 means that half the gravitational energy released is radiated and half raises the internal energy, so the star heats up as it contracts. Part 2 is the reason $\gamma = 4/3$ (radiation-dominated or ultra-relativistic matter) marks marginal binding.

## Depends on

- [Lower bound on the central pressure of a star](central-pressure-lower-bound.md)

## Proof depends on

None.

## Expansion

Multiply hydrostatic equilibrium by $4\pi r^3$ and integrate over $[0, R]$. Integration by parts gives $\int_0^R 4\pi r^3\,dP = [4\pi r^3 P]_0^R - 3\int_0^R 4\pi r^2 P\,dr = -3\int_V P\,dV$, since $P(R) = 0$; the right-hand side is $-\int_0^R G m\,4\pi r\rho\,dr = E_{\mathrm{gr}}$. Since $M>0$ and $\rho$ is continuous and nonnegative, $\rho>0$ on some interval $(a,b)\subset(0,R)$. For $a<r<b$, the mass between $a$ and $r$ is positive, so $m(r)>0$. Thus $4\pi Gm(r)r\rho(r)$ is nonnegative everywhere and strictly positive on $(a,b)$, giving $E_{\mathrm{gr}}<0$ even if the outer layers have zero density. Part 2 substitutes $P = (\gamma - 1)\rho u$.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), Section 2.3: Eqs. (2.23)–(2.24) (part 1), Eqs. (2.30)–(2.34) (part 2, the general form with $u = \varphi P/\rho$, so $\varphi = 1/(\gamma - 1)$ and the bound condition $\varphi < 3$ is $\gamma > 4/3$) and Eqs. (2.25)–(2.27) (part 3, the ideal gas).
- Queen's University Belfast, PHY412 *Stellar Structure and Evolution*, [lecture list](https://star.pst.qub.ac.uk/~sjs/teaching/stellarevol/index.html), Lecture 3: the virial theorem.
