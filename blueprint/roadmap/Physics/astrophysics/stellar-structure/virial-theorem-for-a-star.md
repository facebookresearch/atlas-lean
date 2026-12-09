# Virial theorem for a star in hydrostatic equilibrium

For a spherical star in hydrostatic equilibrium with zero surface pressure, three times the volume integral of the pressure equals minus the gravitational energy; for a gas with $P = (\gamma - 1)\rho u$ the star is bound exactly when $\gamma > 4/3$.

Let $R > 0$, let $G > 0$ be the gravitational constant, and let $\rho : [0, R] \to [0, \infty)$ be continuous, with mass function $m(r) = \int_0^r 4\pi s^2 \rho(s)\,ds$ and total mass $M = m(R) > 0$. Let the pressure $P : [0, R] \to \mathbb{R}$ be continuously differentiable (one-sided at the ends), with $P(R) = 0$ and hydrostatic equilibrium $dP/dr = -G\,m(r)\,\rho(r)/r^2$ for $0 < r \le R$, as in the [lower bound on the central pressure](central-pressure-lower-bound.md). Define the gravitational energy and the pressure integral

$$
E_{\mathrm{gr}} = -\int_0^R \frac{G\,m(r)}{r}\,4\pi r^2\rho(r)\,dr, \qquad \int_V P\,dV = \int_0^R 4\pi r^2 P(r)\,dr.
$$

**Theorem.**

1. $3\displaystyle\int_V P\,dV = -E_{\mathrm{gr}}$, and $E_{\mathrm{gr}} < 0$.
2. If moreover $P = (\gamma - 1)\rho u$ on $(0, R)$, where $u = P/((\gamma - 1)\rho)$ is the specific internal energy with a constant $\gamma > 1$ (so $P = 0$ wherever $\rho = 0$), and $E_{\mathrm{int}} = \int_V \rho u\,dV$, then

    $$
    E_{\mathrm{int}} = -\frac{E_{\mathrm{gr}}}{3(\gamma - 1)}, \qquad E_{\mathrm{int}} + E_{\mathrm{gr}} = \frac{3\gamma - 4}{3(\gamma - 1)}\,E_{\mathrm{gr}};
    $$

    the total energy is negative if and only if $\gamma > 4/3$, and zero for $\gamma = 4/3$.

3. Under the hypothesis of part 2 with $\gamma = 5/3$ (a monatomic ideal gas), $E_{\mathrm{int}} = -E_{\mathrm{gr}}/2$ and the total energy is $E_{\mathrm{gr}}/2$.

## Remarks

**The source's claims beyond the statement above.** Of the ideal-gas form of part 3, the source writes (Pols, Section 2.3): "The virial theorem tells us that a more tightly bound star must have a higher internal energy, i.e. it must be hotter. In other words, a star that contracts quasi-statically must get hotter in the process." On the total energy it continues (Section 2.3.1):

> Therefore a star can be said to have a negative heat capacity. Half the energy liberated by contraction is used for heating the star, the other half is radiated away.
>
> For the case of a star that is dominated by radiation pressure, we find that $E_{\rm int} = -E_{\rm gr}$, and therefore the total energy $E_{\rm tot} = 0$. Therefore a star dominated by radiation pressure (or more generally, by the pressure of relativistic particles) is only marginally bound.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 1–4](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf), Section 2.3: Eqs. (2.23)–(2.24) (part 1), Eqs. (2.30)–(2.34) (part 2, the general form with $u = \varphi P/\rho$, so $\varphi = 1/(\gamma - 1)$ and the bound condition $\varphi < 3$ is $\gamma > 4/3$) and Eqs. (2.25)–(2.27) (part 3, the ideal gas).
- Queen's University Belfast, PHY412 *Stellar Structure and Evolution*, [lecture list](https://star.pst.qub.ac.uk/~sjs/teaching/stellarevol/index.html), Lecture 3: the virial theorem.
