# Endemic equilibrium and Routh–Hurwitz stability of the SIRWS model with asymmetric immunity partition

**Model (SIRWS).** In a normalized population ($S + I + R + W = 1$) with birth and death rate $\mu > 0$, transmission rate $\beta > 0$ and recovery rate $\gamma > 0$, recovered individuals pass from full immunity $R$ to waning immunity $W$ and then back to $S$. The total immune period is $1/\kappa$, split into a full-immunity period $1/(\alpha\kappa)$ and a waning period $1/(\omega\kappa)$ with $\alpha, \omega > 1$ and

$$
\frac{1}{\alpha\kappa} + \frac{1}{\omega\kappa} = \frac{1}{\kappa}, \qquad\text{i.e.}\qquad \omega = \frac{\alpha}{\alpha - 1}.
$$

Exposure of a $W$ individual to infection boosts it back to $R$ at rate $\nu\beta I$ ($\nu > 0$):

$$
\begin{aligned}
\dot S &= -\beta I S + \omega\kappa W + \mu(1 - S), &
\dot I &= \beta I S - (\gamma + \mu) I,\\
\dot R &= \gamma I - \alpha\kappa R + \nu\beta I W - \mu R, &
\dot W &= \alpha\kappa R - \omega\kappa W - \nu\beta I W - \mu W .
\end{aligned}
$$

The classical symmetric case is $\alpha = \omega = 2$.

**Statement.** Assume also $\kappa > 0$. Since $W = 1 - S - I - R$, the state is $(S, I, R)$ and the system is the first three equations with $W$ replaced. A state is linearly stable when every complex eigenvalue of the linearization of the system there has negative real part, and linearly unstable when some eigenvalue has positive real part. Let $\mathcal{R}_0 = \beta/(\gamma + \mu)$; it equals the spectral radius of the one-by-one next-generation matrix $\beta\,(\gamma + \mu)^{-1}$.

1. *Equilibria.* $(1, 0, 0)$ is an equilibrium, and it is the only equilibrium with $I = 0$. If $\mathcal{R}_0 \le 1$, it is the only equilibrium with $S, I, R \ge 0$ and $S + I + R \le 1$. If $\mathcal{R}_0 > 1$, the endemic state with $S^* = (\gamma + \mu)/\beta$,

$$
I^* = \frac{\sqrt{(c_1\nu + c_2)^2 + c_3\nu} + c_1\nu - c_2}{2\beta\nu(\gamma + \mu)}
$$

   and $R^* = \big((\omega\kappa + \mu)(1 - S^*) - (\gamma + \mu + \omega\kappa) I^*\big)/(\omega\kappa)$ is an equilibrium with $S^*, I^*, R^* > 0$ and $S^* + I^* + R^* < 1$, where $c_1 = \mu(\beta - \gamma - \mu)$, $c_2 = (\gamma + \mu)(\alpha + \omega)\kappa + \mu(\gamma + \mu) + \alpha\omega\kappa^2$ and $c_3 = 4\gamma(\beta - \gamma - \mu)\alpha\omega\kappa^2$; every equilibrium with $S, I, R \ge 0$ and $S + I + R \le 1$ is $(1, 0, 0)$ or this one.
2. *Forward bifurcation.* The disease-free equilibrium is linearly stable if $\mathcal{R}_0 < 1$ and linearly unstable if $\mathcal{R}_0 > 1$. With the other parameters fixed and $\beta$ varying, the endemic state given by the formulas above (with the square root of a negative number taken to be $0$) tends to $(1, 0, 0)$ as $\beta \to \gamma + \mu$; for every $\beta$ slightly above $\gamma + \mu$ it has $I^* > 0$ and is linearly stable, and for every $\beta$ slightly below $\gamma + \mu$ it is an equilibrium with $I^* < 0$ that is linearly unstable.
3. *Stability of the endemic equilibrium.* If $\mathcal{R}_0 > 1$, the characteristic polynomial of the linearization at the endemic equilibrium is $\lambda^3 + a_1\lambda^2 + a_2\lambda + a_3$ with $a_1, a_2, a_3 > 0$. With $y_\nu(\alpha) = a_1a_2 - a_3$, the endemic equilibrium is linearly stable if and only if $y_\nu(\alpha) > 0$, it is linearly unstable if $y_\nu(\alpha) < 0$, and if $y_\nu(\alpha) = 0$ its eigenvalues are $-a_1$ and $\pm i\sqrt{a_2}$, with $i\sqrt{a_2}$ a simple root of the characteristic polynomial.
4. *Partition symmetry.* For every $a > 1$, with $\omega = a/(a - 1)$, $\kappa(a + \omega) = \kappa a\omega = \kappa a^2/(a - 1) \ge 4\kappa$, with equality if and only if $a = 2$, and $a \mapsto \kappa a^2/(a - 1)$ maps $(1, \infty)$ onto $[4\kappa, \infty)$. There is a function $Y$ with $y_\nu(a) = Y(\kappa a^2/(a - 1))$ for every $a > 1$, and $a \mapsto y_\nu(a)$ is continuous on $(1, \infty)$. The map $a \mapsto a/(a - 1)$ is a bijection from $(1, 2)$ onto $(2, \infty)$; for every $a > 1$, the parameter $\alpha = a/(a - 1)$ has $\omega = a$, and the characteristic polynomials at the endemic equilibria for $\alpha = a$ and $\alpha = a/(a - 1)$ are equal, so are their values of $y_\nu$, and one is linearly stable if and only if the other is. If $\mathcal{R}_0 > 1$, $\alpha = 2$ is a local extremum of $a \mapsto y_\nu(a)$, and $y_\nu(a) \ne y_\nu(2)$ for every $a \ne 2$ close enough to $2$.

## Sources

- Richmond Opoku-Sarkodie, Ferenc A. Bartha, Mónika Polner and Gergely Röst, "Dynamics of an SIRWS model with waning of immunity and varying immune boosting period", *Journal of Biological Dynamics* 16 (2022), 596–618, <https://doi.org/10.1080/17513758.2022.2109766>. Preprint version: arXiv:2201.07137 (2022), Section 2 (equilibria, Routh–Hurwitz criterion and the $\eta$ substitution), Theorem 1, and Appendices A1–A3 (equilibrium formula, transcritical criterion, composite Taylor coefficients), <https://doi.org/10.48550/arXiv.2201.07137>.
