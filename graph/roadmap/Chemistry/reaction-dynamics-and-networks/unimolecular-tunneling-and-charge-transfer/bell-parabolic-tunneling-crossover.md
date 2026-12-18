# Bell Parabolic-Barrier Thermal Tunneling Formula

For a parabolic barrier of height $E_b$ with transmission truncated below zero energy, the thermal tunneling factor equals $(u/2)/\sin(u/2)$ minus an explicit alternating series, $u=\hbar\omega_b/(k_BT)$; Bell's formula keeps its first term, and the divergence of $(u/2)/\sin(u/2)$ at $u=2\pi$ marks the crossover temperature.

Let $E_b>0$ be the barrier height above the reactant energy zero, $\omega_b>0$ the barrier frequency, $\beta=1/(k_BT)>0$ and $u=\beta\hbar\omega_b$. Take the parabolic transmission probability $P(E)=\big[1+\exp(-2\pi(E-E_b)/(\hbar\omega_b))\big]^{-1}$ for $E\ge 0$ and $P(E)=0$ for $E<0$, and define the tunneling factor

$$
Q_t(\beta)=\beta\int_0^\infty P(E)\,e^{-\beta(E-E_b)}\,dE .
$$

**Statement.** (i) $Q_t(\beta)$ is finite and real-analytic for every $\beta>0$.

(ii) For $0<u<2\pi$,

$$
Q_t=\frac{u/2}{\sin(u/2)}-\sum_{k\ge 1}(-1)^{k+1}\frac{u}{2\pi k-u}\exp\!\Big(-\frac{(2\pi k-u)E_b}{\hbar\omega_b}\Big),
$$

with an absolutely convergent series. Bell's formula is the $k=1$ truncation

$$
Q_t\approx\frac{u/2}{\sin(u/2)}-\frac{u}{2\pi-u}\exp\!\Big(\frac{(u-2\pi)E_b}{u\,k_BT}\Big),
$$

whose error is at most $\frac{u}{4\pi-u}\exp\big(-(4\pi-u)E_b/(\hbar\omega_b)\big)$ in absolute value.

(iii) The leading term $(u/2)/\sin(u/2)$ tends to $+\infty$ as $u\to 2\pi^-$, i.e. as $T$ decreases to the crossover temperature $T_c=\hbar\omega_b/(2\pi k_B)$, while $Q_t$ itself stays finite there because the singular parts of the leading term and of the $k=1$ term cancel. For $u>2\pi$ the integral is dominated by energies near $E=0$, and $Q_t\sim\frac{u}{u-2\pi}\exp\big((u-2\pi)E_b/(\hbar\omega_b)\big)$ as $E_b/(\hbar\omega_b)\to\infty$ at fixed $u>2\pi$.

## Context

Bell's formula is the classical working expression for tunneling corrections in proton- and hydrogen-transfer kinetics and kinetic isotope effects. The crossover temperature separates thermally activated barrier crossing from deep tunneling.

## Depends on

- [Wigner Leading-Order Tunneling Correction](wigner-tunneling-correction.md)

## Proof depends on

- [Wigner Leading-Order Tunneling Correction](wigner-tunneling-correction.md)

## Expansion

Write the truncated integral as the full-line parabolic integral, equal to $(u/2)/\sin(u/2)$ for $0<u<2\pi$, minus the integral over $E<0$. On $E<0$ expand $P(E)=\sum_{k\ge 1}(-1)^{k+1}e^{2\pi k(E-E_b)/(\hbar\omega_b)}$, a geometric series converging uniformly there, and integrate termwise to obtain the series; its terms alternate and decrease in modulus, which gives the error bound. Finiteness for all $\beta$ holds because the integrand is bounded by $e^{\beta E_b}$ times an integrable function on $[0,\infty)$, and the large-$E_b$ asymptotics for $u>2\pi$ follow from Laplace's method at the endpoint $E=0$. The prerequisites are dominated convergence for termwise integration, the alternating series estimate, and endpoint Laplace asymptotics.

## Sources

- [R. P. Bell, The tunnel effect correction for parabolic potential barriers, Trans. Faraday Soc. 55 (1959) 1–4](https://doi.org/10.1039/tf9595500001)
