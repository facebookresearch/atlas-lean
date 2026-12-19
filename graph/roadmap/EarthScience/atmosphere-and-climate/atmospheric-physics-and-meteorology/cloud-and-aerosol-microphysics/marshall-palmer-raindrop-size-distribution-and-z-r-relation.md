# Marshall–Palmer raindrop size distribution and power-law Z–R relation

**Theorem.** For the exponential raindrop spectrum $N(D) = N_0 e^{-\Lambda D}$ and fall speed $v(D) = c D^\beta$, the moments are Gamma functions, giving water content $\pi\rho_w N_0/\Lambda^4$, reflectivity $Z = 720 N_0/\Lambda^7$, and at fixed $N_0$ the exact power law $Z = A R^{7/(4+\beta)}$.

Let $N_0 > 0$ and $\Lambda > 0$, and let $N(D)\,dD$ be the number of drops per unit volume with diameters in $[D, D + dD]$, $D \ge 0$. Assume spherical drops of water density $\rho_w > 0$, still air, terminal fall speed $v(D) = c D^\beta$ with $c > 0$ and $\beta \ge 0$, and Rayleigh scattering for the radar reflectivity factor $Z = \int_0^\infty D^6 N(D)\,dD$.

**Statement.** For every real $k > -1$ the $k$-th moment is

$$
M_k = \int_0^\infty D^k N_0 e^{-\Lambda D}\,dD = \frac{N_0\,\Gamma(k + 1)}{\Lambda^{k+1}} .
$$

Hence the number concentration is $N_0/\Lambda$, the liquid water content is $W = (\pi\rho_w/6)M_3 = \pi\rho_w N_0/\Lambda^4$, the reflectivity factor is $Z = M_6 = 720\,N_0/\Lambda^7$, and the rainfall rate (volume flux of water) is

$$
R = \frac{\pi}{6}\int_0^\infty D^3 v(D) N(D)\,dD = \frac{\pi c\,N_0\,\Gamma(4 + \beta)}{6\,\Lambda^{4+\beta}} .
$$

For fixed $N_0$, $R$ is a strictly decreasing bijection of $\Lambda \in (0, \infty)$ onto $(0, \infty)$, and eliminating $\Lambda$ gives

$$
Z = A\,R^{7/(4+\beta)}, \qquad A = 720\,N_0\left(\frac{6}{\pi c\,N_0\,\Gamma(4 + \beta)}\right)^{7/(4+\beta)} .
$$

**Proof.** Substituting $y = \Lambda D$ turns $M_k$ into $N_0\Lambda^{-k-1}$ times Euler's integral $\int_0^\infty y^k e^{-y}\,dy = \Gamma(k + 1)$, the [gamma function](../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md), whose recurrence gives $\Gamma(4) = 6$ and $\Gamma(7) = 6! = 720$. Then solve the rainfall-rate formula for $\Lambda = (\pi c N_0\Gamma(4 + \beta)/(6R))^{1/(4+\beta)}$ and insert it into $Z$.

Separately, Marshall and Palmer fitted $N_0 = 0.08\ \mathrm{cm^{-4}}$ and $\Lambda = (41\ \mathrm{cm^{-1}})\,(R/(1\ \mathrm{mm\,h^{-1}}))^{-0.21}$; that empirical law is not needed for the exact idealized exponent. A fall-speed exponent $\beta$ near $0.67$ gives $Z \propto R^{1.5}$, and the exponent $7/(4+\beta)$ depends only on the fall-speed law.

## Depends on

- [Recurrence of the gamma function](../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)

## Proof depends on

- [Recurrence of the gamma function](../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)

## Sources

- J. S. Marshall and W. M. Palmer, The distribution of raindrops with size, J. Meteor. 5 (1948), 165–166, [DOI:10.1175/1520-0469(1948)005<0165:TDORWS>2.0.CO;2](https://doi.org/10.1175/1520-0469%281948%29005%3C0165:TDORWS%3E2.0.CO;2)
- R. R. Rogers and M. K. Yau, A Short Course in Cloud Physics, 3rd ed., Pergamon Press (1989), Chapter 11
