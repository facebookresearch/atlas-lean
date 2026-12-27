# Closed-form solution of the non-population-conserving SIR model

**Model (SIR-NC).** With infection rate $\lambda > 0$ and total removal rate $\gamma > 0$ (recovery, death, quarantine), and $S(0) > 0$, $I(0) > 0$,

$$\dot S = -\lambda\,\frac{I S}{S + I}, \qquad \dot I = \lambda\,\frac{I S}{S + I} - \gamma I,$$

and any removed sub-compartment with rate $\beta < \gamma$ (for example recoveries) is recovered by quadrature, $R(t) = \beta\int_0^t I(s)\,ds$. An outbreak occurs (initially $\dot I > 0$) iff $\lambda/\gamma > 1 + I(0)/S(0)$.

**Theorem.** Let $C = S(0)/I(0)$ and $\lambda \ne \gamma$. Then

$$I(t) = I(0)\Big(\frac{1 + C e^{-(\lambda - \gamma)t}}{1 + C}\Big)^{-\frac{\lambda}{\lambda - \gamma}} e^{-\gamma t}, \qquad S(t) = S(0)\Big(\frac{e^{(\lambda - \gamma)t} + C}{1 + C}\Big)^{-\frac{\lambda}{\lambda - \gamma}},$$

and, for $\lambda > \gamma$, the infected curve peaks at

$$T_{\max} = \frac{\Big(\log\Big[C\,\dfrac{\lambda - \gamma}{\gamma}\Big]\Big)^+}{\lambda - \gamma},$$

while for $\lambda < \gamma$ the infected curve decreases from the start and $T_{\max} = 0$.

For time-dependent rates $\lambda(t) \ge 0$, $\gamma(t) > 0$, $t \ge 0$, that are piecewise continuous (continuous except at finitely many jumps in each bounded interval, as piecewise-constant rates are), and a solution $S(t), I(t)$ that is continuous and satisfies the equations at every $t \ge 0$ at which $\lambda$ and $\gamma$ are continuous, $I(t) = I(0)\exp\Big(\int_0^t \Big[\frac{\lambda(s)\, C e^{-\int_0^s(\lambda - \gamma)}}{1 + C e^{-\int_0^s(\lambda - \gamma)}} - \gamma(s)\Big] ds\Big)$. If $I$ attains its maximum over $t \ge 0$ at a time $T_{\max} > 0$ at which $\lambda$ and $\gamma$ are continuous, then $T_{\max}$ solves $\int_0^{T_{\max}} (\lambda - \gamma)\,dt = \big(\log[C(\lambda(T_{\max}) - \gamma(T_{\max}))/\gamma(T_{\max})]\big)^+$.

With infections imported at a constant rate $\nu \ge 0$ from other communities,

$$\dot S = -\lambda\,\frac{I S}{S + I} - \nu S, \qquad \dot I = \lambda\,\frac{I S}{S + I} + \nu S - \gamma I,$$

the solution is explicit up to one convolution integral: if $\lambda \ne \gamma$, $\lambda - \gamma + \nu \ne 0$ and $I(0)(\lambda - \gamma + \nu) + S(0)\nu \ne 0$, then, with $C_1 = \dfrac{S(0)(\lambda - \gamma)}{I(0)(\lambda - \gamma + \nu) + S(0)\nu}$ and $k = \lambda - \gamma + \nu$,

$$S(t) = S(0)\Big(\frac{1 + C_1 e^{-k t}}{1 + C_1}\Big)^{-\frac{\lambda}{\lambda - \gamma}} e^{-(\lambda + \nu)t},$$

$$I(t) = I(0)\Big(\frac{1 + C_1 e^{-k t}}{1 + C_1}\Big)^{-\frac{\lambda}{\lambda - \gamma}} e^{-\gamma t} + \nu \int_0^t \Big(\frac{1 + C_1 e^{-k t}}{1 + C_1 e^{-k s}}\Big)^{-\frac{\lambda}{\lambda - \gamma}} e^{-\gamma(t - s)}\, S(s)\,ds.$$

## Remarks

The source's claims beyond the statement above. Borkar and Manjunath (arXiv:2010.06445v2) state the time-dependent formulas, Eq. (5), for any rates $\lambda(t), \gamma(t)$, $t \ge 0$, with no condition on the rates or on what a solution is, and apply their formulas to piecewise-constant rates (§2.1, Fig. 4) (not read; unverified). Their equation for $T_{\max}$ comes from setting $\dot I = 0$, and they note that it may have several solutions and that a solution need not be a maximum (§2.1, the Remark after Theorem 1) (not read; unverified). Their Theorem 1 gives the constant-rate $T_{\max}$ of Eq. (4) for every $\lambda \ne \gamma$ (§2.1) (not read; unverified), and their Theorem 2 gives the formulas with imported infections, Eq. (10), with no condition on $\lambda$, $\gamma$ and $\nu = p_e\mu_e$ (§3.1) (not read; unverified).

## Sources

- Vivek S. Borkar, D. Manjunath, "Revisiting SIR in the Age of COVID-19: Explicit Solutions and Control Problems", SIAM Journal on Control and Optimization 60 (2022), S370–S395, <https://doi.org/10.1137/20m1372913>. Published version of arXiv:2010.06445, cited next; locators there refer to the arXiv version.
- Vivek S. Borkar, D. Manjunath, "Revisiting SIR in the age of COVID-19: Explicit Solutions and Control Problems", arXiv:2010.06445v2 (2020). Section 1.2 (SIR-NC model), Section 2.1 (Eqs. (2)–(3), outbreak condition, Theorem 1 with Eqs. (4)–(5) and the Remark after it, piecewise-constant rates and Fig. 4), Section 3.1 (imported infections, Theorem 2, Eq. (10)) (not read; unverified). <https://doi.org/10.48550/arXiv.2010.06445>
