# Nondimensionalization of the adiabatic stirred-tank reactor

Consider an adiabatic stirred-tank reactor of constant volume and pressure with dilution rate $D = Q/V > 0$, feed
concentration $C_{\mathrm{in}} > 0$, feed absolute temperature $T_{\mathrm{in}} > 0$ and one first-order reaction with
Arrhenius rate constant $k_0 e^{-E_a/(R T)}$, $k_0, E_a, R > 0$, constant density times heat capacity $\rho c_p > 0$
for feed and contents, and temperature-independent reaction enthalpy $\Delta H \le 0$:

$$C' = D(C_{\mathrm{in}} - C) - k_0 e^{-E_a/(R T)}\,C, \qquad
T' = D(T_{\mathrm{in}} - T) + \frac{-\Delta H}{\rho c_p}\,k_0 e^{-E_a/(R T)}\,C .$$

With $\tau = D t$, $c = C/C_{\mathrm{in}}$, $\theta = T/T_{\mathrm{in}}$, $a = \log(k_0/D)$, $b = E_a/(R T_{\mathrm{in}}) > 0$
and $\beta = -\Delta H\,C_{\mathrm{in}}/(\rho c_p T_{\mathrm{in}}) \ge 0$, the dimensionless adiabatic reactor with parameters
$a$, $b$, $\beta$ is the system

$$\frac{\mathrm{d}c}{\mathrm{d}\tau} = 1 - c - e^{a - b/\theta}\,c, \qquad
\frac{\mathrm{d}\theta}{\mathrm{d}\tau} = 1 - \theta + \beta\,e^{a - b/\theta}\,c .$$

A pair $(C, T)$ with $T > 0$ on a time interval $I$ solves the dimensional balances on $I$ if and only if $(c, \theta)$,
with $\theta > 0$, solves this system on the rescaled interval $D I$; equilibria with positive temperature correspond in
the same way, and $C(0) \in [0, C_{\mathrm{in}}]$ and $T(0) > 0$ hold if and only if $c(0) \in [0, 1]$ and $\theta(0) > 0$.

## Sources

- J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*, 2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing; freely distributed by the authors at <https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/> (page numbers below are the printed ones): Section 6.3, the transient material and energy balances, Equations 6.30–6.32 (pp. 284–285); Section 6.3.1, the material balance before Equation 6.37 and the energy balance with $U^o = 0$ (pp. 288–289).
